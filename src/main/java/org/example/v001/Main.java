package org.example.v001;

import java.awt.BorderLayout;
import java.awt.Color;
import java.awt.Dimension;
import java.awt.FlowLayout;
import java.awt.Font;
import java.awt.Graphics;
import java.awt.Graphics2D;
import java.awt.RenderingHints;
import java.awt.event.KeyAdapter;
import java.awt.event.KeyEvent;
import java.io.File;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.ConcurrentHashMap;

import javax.sound.midi.MidiDevice;
import javax.sound.midi.MidiEvent;
import javax.sound.midi.MidiMessage;
import javax.sound.midi.MidiSystem;
import javax.sound.midi.MetaMessage;
import javax.sound.midi.Receiver;
import javax.sound.midi.Sequence;
import javax.sound.midi.ShortMessage;
import javax.sound.midi.Track;
import javax.swing.JButton;
import javax.swing.JComboBox;
import javax.swing.JFileChooser;
import javax.swing.JFrame;
import javax.swing.JLabel;
import javax.swing.JOptionPane;
import javax.swing.JPanel;
import javax.swing.JSlider;
import javax.swing.SwingUtilities;
import javax.swing.Timer;
import javax.swing.filechooser.FileNameExtensionFilter;

public class Main extends JFrame {
    private static final long serialVersionUID = 1L;
    private PianoPanel pianoPanel = null;
    
    // q, 2, w, 3, e, r, 5, t, 6, y, 7, u, i, 9, o, 0, p 키맵 설정
    private Map<Integer, Integer> normalKeyMap = new HashMap<>(); // 백건 (온음)
    private Map<Integer, Integer> shiftKeyMap = new HashMap<>();  // 흑건 (반음)
    
    private MidiDevice outDevice = null;
    private Receiver receiver = null;
    private String targetPortName = "loopMIDI Port";

    private Map<Integer, Integer> physicalKeyToMidi = new ConcurrentHashMap<>();
    private Set<Integer> activeMidiNotes = ConcurrentHashMap.newKeySet();

    private volatile int releaseTime = 100; // Sustain Release Time (ms)
    private boolean isSpacePressed = false;
    private boolean isShiftPressed = false;
    private boolean isSustainToggled = false;

    // --- Reverb Settings ---
    private boolean isReverbOn = false;
    private int reverbDepth = 64; 

    // --- Transpose Settings & Limits ---
    private int transposeAmount = 0; // 반음 단위
    private static final int OCTAVE_STEP = 12;

    // 88전체 건반 범위 지정 (A0 ~ C8)
    private static final int PIANO_START_NOTE = 21; // A0
    private static final int PIANO_END_NOTE = 108;  // C8

    private static final int MIN_TRANSPOSE = -36; 
    private static final int MAX_TRANSPOSE = 36;   

    // --- MIDI Rhythm Game Engine Data ---
    private List<MidiNoteEvent> midiNoteEvents = new ArrayList<>();
    private List<TempoEvent> tempoEvents = new ArrayList<>(); // 템포 체인지 목록
    private long midiCurrentTick = 0;
    private long midiTotalTicks = 0;
    private int resolution = 480;
    
    private double currentBpm = 120.0;
    private double bpmMultiplier = 1.0; // UI 조절용 배속 (0.5x ~ 2.0x)
    private long viewWindowMs = 3000;   // 노트 낙하 가시 거리 (ms 단위, 스크롤 속도 조절용)

    private boolean isMidiPlaying = false;
    private Timer gameLoopTimer;
    private long lastFrameTime = 0;

    // --- UI Components ---
    private JComboBox<MidiDeviceItem> midiDeviceComboBox;
    private List<MidiDevice.Info> availableMidiInfos = new ArrayList<>();
    private JSlider speedSlider;
    private JSlider scrollSlider;
    private JLabel statusInfoLabel;

    // 템포(BPM) 관리용 클래스
    private static class TempoEvent {
        long tick;
        double bpm;
        double msPerTick;

        public TempoEvent(long tick, double bpm, int resolution) {
            this.tick = tick;
            this.bpm = Math.max(10.0, bpm); // 0 나누기 방지
            this.msPerTick = (60000.0 / this.bpm) / resolution;
        }
    }

    // MIDI 노트 이벤트 클래스
    private static class MidiNoteEvent {
        int noteNumber;
        long startTick;
        long endTick;
        boolean autoPlayed;
        long startMs;
        long endMs;

        public MidiNoteEvent(int noteNumber, long startTick, long endTick) {
            this.noteNumber = noteNumber;
            this.startTick = startTick;
            this.endTick = endTick;
            this.autoPlayed = false;
        }
    }

    private static class MidiDeviceItem {
        private final MidiDevice.Info info;

        public MidiDeviceItem(MidiDevice.Info info) {
            this.info = info;
        }

        public MidiDevice.Info getInfo() {
            return info;
        }

        @Override
        public String toString() {
            if (info == null) return "-- Select MIDI Device --";
            return info.getName() + " (" + info.getDescription() + ")";
        }
    }

    public Main() {
        setVirtualPianoKeyMap();
        pianoPanel = new PianoPanel();
        setFrame();
        refreshMidiDevices();
        updateStatus();
        initGameLoop();
    }

    // 틱을 밀리초(ms)로 변환하는 함수 (템포 변경 반영)
    private long tickToMs(long tick) {
        if (tempoEvents.isEmpty()) {
            double defaultMsPerTick = (60000.0 / (currentBpm * bpmMultiplier)) / resolution;
            return (long)(tick * defaultMsPerTick);
        }

        TempoEvent activeTempo = tempoEvents.get(0);
        for (TempoEvent te : tempoEvents) {
            if (te.tick <= tick) {
                activeTempo = te;
            } else {
                break;
            }
        }

        long accumulatedMs = 0;
        long currentTick = 0;
        double effectiveMultiplier = bpmMultiplier;

        for (TempoEvent te : tempoEvents) {
            if (te.tick >= tick) break;
            long deltaTicks = te.tick - currentTick;
            accumulatedMs += (long)(deltaTicks * (te.msPerTick / effectiveMultiplier));
            currentTick = te.tick;
            activeTempo = te;
        }

        long remainingTicks = tick - currentTick;
        accumulatedMs += (long)(remainingTicks * (activeTempo.msPerTick / effectiveMultiplier));
        return accumulatedMs;
    }

    private void recalculateNoteTimings() {
        for (MidiNoteEvent ev : midiNoteEvents) {
            ev.startMs = tickToMs(ev.startTick);
            ev.endMs = tickToMs(ev.endTick);
        }
    }

    private void initGameLoop() {
        lastFrameTime = System.currentTimeMillis();
        gameLoopTimer = new Timer(16, e -> {
            long now = System.currentTimeMillis();
            long deltaTime = now - lastFrameTime;
            lastFrameTime = now;

            if (isMidiPlaying) {
                long deltaMs = (long)(deltaTime * bpmMultiplier);
                long nextCurrentMs = tickToMs(midiCurrentTick) + deltaMs;
                
                // 밀리초를 다시 현재 틱으로 역산 대략 추적 혹은 ms 기반 재생 추적
                midiCurrentTick = msToTick(nextCurrentMs);

                // 매핑되지 않은 외곽 노트 자동 연주 처리 (Auto-Play)
                for (MidiNoteEvent ev : midiNoteEvents) {
                    if (!ev.autoPlayed && ev.startTick <= midiCurrentTick) {
                        if (!isKeyMapped(ev.noteNumber)) {
                            noteON(ev.noteNumber);
                            activeMidiNotes.add(ev.noteNumber);
                            
                            final int noteToOff = ev.noteNumber;
                            new Thread(() -> {
                                try {
                                    long duration = Math.max(50, ev.endMs - ev.startMs);
                                    Thread.sleep(duration);
                                } catch (InterruptedException ignored) {}
                                activeMidiNotes.remove(noteToOff);
                                noteOFF(noteToOff);
                            }).start();
                        }
                        ev.autoPlayed = true;
                    }
                }

                long totalDurationMs = tickToMs(midiTotalTicks);
                if (tickToMs(midiCurrentTick) > totalDurationMs + 1000) {
                    midiCurrentTick = 0;
                    for (MidiNoteEvent ev : midiNoteEvents) {
                        ev.autoPlayed = false;
                    }
                }
            }
            if (pianoPanel != null) {
                pianoPanel.repaint();
            }
        });
        gameLoopTimer.start();
    }

    private long msToTick(long targetMs) {
        if (tempoEvents.isEmpty()) return (long)(targetMs / (((60000.0 / (currentBpm * bpmMultiplier)) / resolution)));
        
        long accumulatedMs = 0;
        long currentTick = 0;
        double effectiveMultiplier = bpmMultiplier;

        for (int i = 0; i < tempoEvents.size(); i++) {
            TempoEvent te = tempoEvents.get(i);
            long nextTick = (i + 1 < tempoEvents.size()) ? tempoEvents.get(i + 1).tick : midiTotalTicks;
            long deltaTicks = nextTick - te.tick;
            long segmentMs = (long)(deltaTicks * (te.msPerTick / effectiveMultiplier));

            if (accumulatedMs + segmentMs >= targetMs) {
                long remainingMs = targetMs - accumulatedMs;
                long ticksInSegment = (long)(remainingMs / (te.msPerTick / effectiveMultiplier));
                return te.tick + ticksInSegment;
            }
            accumulatedMs += segmentMs;
            currentTick = nextTick;
        }
        return midiTotalTicks;
    }

    private void loadMidiFile() {
        JFileChooser fileChooser = new JFileChooser();
        fileChooser.setFileFilter(new FileNameExtensionFilter("MIDI Files (*.mid)", "mid"));
        
        int result = fileChooser.showOpenDialog(this);
        if (result == JFileChooser.APPROVE_OPTION) {
            File file = fileChooser.getSelectedFile();
            try {
                Sequence sequence = MidiSystem.getSequence(file);
                midiNoteEvents.clear();
                tempoEvents.clear();
                midiCurrentTick = 0;
                midiTotalTicks = sequence.getTickLength();
                resolution = sequence.getResolution();
                if (resolution <= 0) resolution = 480;

                // 기본 템포 (120 BPM) 설정 후 메타 이벤트 파싱
                tempoEvents.add(new TempoEvent(0, 120.0, resolution));

                for (Track track : sequence.getTracks()) {
                    Map<Integer, Long> activeNotesMap = new HashMap<>();
                    for (int i = 0; i < track.size(); i++) {
                        MidiEvent event = track.get(i);
                        MidiMessage msg = event.getMessage();
                        long tick = event.getTick();

                        if (msg instanceof MetaMessage) {
                            MetaMessage mm = (MetaMessage) msg;
                            if (mm.getType() == 0x51) { // Tempo 메타 이벤트
                                byte[] data = mm.getData();
                                int mpq = ((data[0] & 0xff) << 16) | ((data[1] & 0xff) << 8) | (data[2] & 0xff);
                                double bpm = 60000000.0 / mpq;
                                tempoEvents.add(new TempoEvent(tick, bpm, resolution));
                            }
                        } else if (msg instanceof ShortMessage) {
                            ShortMessage sm = (ShortMessage) msg;
                            int command = sm.getCommand();
                            int note = sm.getData1();
                            int velocity = sm.getData2();

                            if (command == ShortMessage.NOTE_ON && velocity > 0) {
                                activeNotesMap.put(note, tick);
                            } else if (command == ShortMessage.NOTE_OFF || (command == ShortMessage.NOTE_ON && velocity == 0)) {
                                Long startTick = activeNotesMap.remove(note);
                                if (startTick != null) {
                                    if (note >= PIANO_START_NOTE && note <= PIANO_END_NOTE) {
                                        midiNoteEvents.add(new MidiNoteEvent(note, startTick, tick));
                                    }
                                }
                            }
                        }
                    }
                }

                // 템포 이벤트 정렬 및 각 노트의 시작/종료 밀리초 계산
                tempoEvents.sort((a, b) -> Long.compare(a.tick, b.tick));
                if (!tempoEvents.isEmpty()) {
                    currentBpm = tempoEvents.get(0).bpm;
                }
                recalculateNoteTimings();

                isMidiPlaying = true;
                JOptionPane.showMessageDialog(this, "MIDI 파일 로드 성공! (원곡 BPM 반영 완료)", "성공", JOptionPane.INFORMATION_MESSAGE);
            } catch (Exception ex) {
                ex.printStackTrace();
                JOptionPane.showMessageDialog(this, "MIDI 파일 로드 중 오류가 발생했습니다.", "오류", JOptionPane.ERROR_MESSAGE);
            }
        }
        if (pianoPanel != null) pianoPanel.requestFocusInWindow();
    }

    private void refreshMidiDevices() {
        midiDeviceComboBox.removeAllItems();
        availableMidiInfos.clear();
        midiDeviceComboBox.addItem(new MidiDeviceItem(null));

        MidiDevice.Info[] infos = MidiSystem.getMidiDeviceInfo();
        int autoSelectIndex = -1;

        for (MidiDevice.Info info : infos) {
            try {
                MidiDevice dev = MidiSystem.getMidiDevice(info);
                if (dev.getMaxReceivers() != 0) {
                    availableMidiInfos.add(info);
                    MidiDeviceItem item = new MidiDeviceItem(info);
                    midiDeviceComboBox.addItem(item);

                    if (info.getName().contains(targetPortName)) {
                        autoSelectIndex = midiDeviceComboBox.getItemCount() - 1;
                    }
                }
            } catch (Exception ignored) {}
        }

        if (autoSelectIndex != -1) {
            midiDeviceComboBox.setSelectedIndex(autoSelectIndex);
        } else if (midiDeviceComboBox.getItemCount() > 1) {
            midiDeviceComboBox.setSelectedIndex(1);
        }
    }

    private synchronized void switchMidiDevice(MidiDevice.Info info) {
        if (receiver != null) {
            try { receiver.close(); } catch (Exception ignored) {}
            receiver = null;
        }
        if (outDevice != null && outDevice.isOpen()) {
            try { outDevice.close(); } catch (Exception ignored) {}
            outDevice = null;
        }

        if (info == null) {
            updateStatus();
            return;
        }

        try {
            outDevice = MidiSystem.getMidiDevice(info);
            outDevice.open();
            receiver = outDevice.getReceiver();
            sendSustainCommand(false);
            sendReverbCommand();
        } catch (Exception e) {
            e.printStackTrace();
            outDevice = null;
            receiver = null;
        }
        updateStatus();
    }

    private void setVirtualPianoKeyMap() {
        normalKeyMap.put(KeyEvent.VK_Q, 48); // q = C3
        shiftKeyMap.put(KeyEvent.VK_2,  49); // 2 = C#3
        normalKeyMap.put(KeyEvent.VK_W, 50); // w = D3
        shiftKeyMap.put(KeyEvent.VK_3,  51); // 3 = D#3
        normalKeyMap.put(KeyEvent.VK_E, 52); // e = E3
        normalKeyMap.put(KeyEvent.VK_R, 53); // r = F3
        shiftKeyMap.put(KeyEvent.VK_5,  54); // 5 = F#3
        normalKeyMap.put(KeyEvent.VK_T, 55); // t = G3
        shiftKeyMap.put(KeyEvent.VK_6,  56); // 6 = G#3
        normalKeyMap.put(KeyEvent.VK_Y, 57); // y = A3
        shiftKeyMap.put(KeyEvent.VK_7,  58); // 7 = A#3
        normalKeyMap.put(KeyEvent.VK_U, 59); // u = B3
        normalKeyMap.put(KeyEvent.VK_I, 60); // i = C4
        shiftKeyMap.put(KeyEvent.VK_9,  61); // 9 = C#4
        normalKeyMap.put(KeyEvent.VK_O, 62); // o = D4
        shiftKeyMap.put(KeyEvent.VK_0,  63); // 0 = D#4
        normalKeyMap.put(KeyEvent.VK_P, 64); // p = E4
    }

    private String getMappedKeyLabel(int midiNote) {
        int baseNote = midiNote - transposeAmount;
        for (Map.Entry<Integer, Integer> entry : normalKeyMap.entrySet()) {
            if (entry.getValue() == baseNote) {
                return KeyEvent.getKeyText(entry.getKey()).toLowerCase();
            }
        }
        for (Map.Entry<Integer, Integer> entry : shiftKeyMap.entrySet()) {
            if (entry.getValue() == baseNote) {
                return KeyEvent.getKeyText(entry.getKey()).toLowerCase();
            }
        }
        return null;
    }

    private boolean isKeyMapped(int note) {
        return getMappedKeyLabel(note) != null;
    }

    private void showOptionGuidePopup() {
        String guideMessage = 
            "=== 피아노 컨트롤러 옵션 가이드 (v007) ===\n\n" +
            "- 연주 키맵 (q 키부터 C3 음역대 시작):\n" +
            "  * 백건(온음): q, w, e, r, t, y, u, i, o, p\n" +
            "  * 흑건(반음): 2, 3, 5, 6, 7, 9, 0\n" +
            "- 영역(옥타브) 변환 조작:\n" +
            "  * 좌 / 우 방향키: 옥타브 단위 이동 (±12 반음)\n" +
            "  * 상 / 하 방향키: 반음 미세 조절 (±1 반음)\n" +
            "  * Home 키: 영역 초기화 (0)\n" +
            "- 상단 UI 슬라이더 조절:\n" +
            "  * BPM 배속 슬라이더: 연주 및 낙하 속도 실시간 조절 (0.5x ~ 2.0x)\n" +
            "  * 스크롤 속도 슬라이더: 리듬게임 노트 가시 거리(낙하 속도감) 조절\n" +
            "- 단축키: [F1] 가이드, [Space] 서스테인 페달\n";
        JOptionPane.showMessageDialog(this, guideMessage, "옵션 가이드 (F1)", JOptionPane.INFORMATION_MESSAGE);
    }

    private void applySustainState() {
        sendSustainCommand(isSustainToggled || isSpacePressed);
    }

    private void sendSustainCommand(boolean isOn) {
        try {
            if (receiver != null) {
                ShortMessage msg = new ShortMessage();
                msg.setMessage(ShortMessage.CONTROL_CHANGE, 0, 64, isOn ? 127 : 0);
                receiver.send(msg, -1);
            }
        } catch (Exception e) { e.printStackTrace(); }
    }

    private void sendReverbCommand() {
        try {
            if (receiver != null) {
                ShortMessage msg = new ShortMessage();
                msg.setMessage(ShortMessage.CONTROL_CHANGE, 0, 91, isReverbOn ? reverbDepth : 0);
                receiver.send(msg, -1);
            }
        } catch (Exception e) { e.printStackTrace(); }
    }

    private void noteON(int noteNumber) {
        try {
            if (receiver != null) {
                ShortMessage msg = new ShortMessage();
                msg.setMessage(ShortMessage.NOTE_ON, 0, noteNumber, 93);
                receiver.send(msg, -1);
            }
        } catch (Exception e) { e.printStackTrace(); }
    }

    private void noteOFF(int noteNumber) {
        new Thread(() -> {
            try { Thread.sleep(releaseTime); } catch (InterruptedException e) {}
            try {
                if (receiver != null) {
                    ShortMessage msg = new ShortMessage();
                    msg.setMessage(ShortMessage.NOTE_OFF, 0, noteNumber, 93);
                    receiver.send(msg, -1);
                }
            } catch (Exception e) { e.printStackTrace(); }
        }).start();
    }

    private void updateStatus() {
        String sustain = (isSustainToggled || isSpacePressed) ? "ON" : "OFF";
        int currentOctave = transposeAmount / 12;
        String regionStr = (currentOctave >= 0 ? "+" : "") + currentOctave + " 옥타브";
        String devName = (outDevice != null) ? outDevice.getDeviceInfo().getName() : "None";

        if (statusInfoLabel != null) {
            statusInfoLabel.setText(String.format("장치: [%s] | 영역: %s | BPM: %.1f (%.1fx) | 서스테인: %s", 
                    devName, regionStr, currentBpm * bpmMultiplier, bpmMultiplier, sustain));
        }
    }

    // --- 88건반 전체 렌더링을 지원하는 패널 ---
    private class PianoPanel extends JPanel {
        private static final long serialVersionUID = 1L;

        private final boolean[] isBlackKey = {
            false, true, false, true, false, false, true, false, true, false, true, false
        };

        public PianoPanel() {
            setPreferredSize(new Dimension(1280, 560));
            setBackground(new Color(24, 24, 27));
            setFocusable(true);

            addKeyListener(new KeyAdapter() {
                @Override
                public void keyPressed(KeyEvent e) {
                    int keyCode = e.getKeyCode();

                    if (keyCode == KeyEvent.VK_F1) {
                        showOptionGuidePopup();
                        return;
                    }
                    if (keyCode == KeyEvent.VK_SHIFT) {
                        isShiftPressed = true;
                        updateStatus();
                        return;
                    }
                    if (keyCode == KeyEvent.VK_SPACE) {
                        if (!isSpacePressed) {
                            isSpacePressed = true;
                            applySustainState();
                            updateStatus();
                        }
                        return;
                    }
                    if (keyCode == KeyEvent.VK_LEFT) {
                        transposeAmount = Math.max(transposeAmount - OCTAVE_STEP, MIN_TRANSPOSE);
                        updateStatus();
                        repaint();
                        return;
                    }
                    if (keyCode == KeyEvent.VK_RIGHT) {
                        transposeAmount = Math.min(transposeAmount + OCTAVE_STEP, MAX_TRANSPOSE);
                        updateStatus();
                        repaint();
                        return;
                    }
                    if (keyCode == KeyEvent.VK_UP) {
                        transposeAmount = Math.min(transposeAmount + 1, MAX_TRANSPOSE);
                        updateStatus();
                        repaint();
                        return;
                    }
                    if (keyCode == KeyEvent.VK_DOWN) {
                        transposeAmount = Math.max(transposeAmount - 1, MIN_TRANSPOSE);
                        updateStatus();
                        repaint();
                        return;
                    }
                    if (keyCode == KeyEvent.VK_HOME) {
                        transposeAmount = 0;
                        updateStatus();
                        repaint();
                        return;
                    }

                    if (physicalKeyToMidi.containsKey(keyCode)) return;

                    Integer note = null;
                    if (shiftKeyMap.containsKey(keyCode)) {
                        note = shiftKeyMap.get(keyCode);
                    } else {
                        note = normalKeyMap.get(keyCode);
                    }

                    if (note != null) {
                        int transposedNote = note + transposeAmount;
                        if (transposedNote >= PIANO_START_NOTE && transposedNote <= PIANO_END_NOTE) {
                            physicalKeyToMidi.put(keyCode, transposedNote);
                            activeMidiNotes.add(transposedNote);
                            noteON(transposedNote);
                            repaint();
                        }
                    }
                }

                @Override
                public void keyReleased(KeyEvent e) {
                    int keyCode = e.getKeyCode();
                    if (keyCode == KeyEvent.VK_SHIFT) {
                        isShiftPressed = false;
                        updateStatus();
                        return;
                    }
                    if (keyCode == KeyEvent.VK_SPACE) {
                        isSpacePressed = false;
                        applySustainState();
                        updateStatus();
                        return;
                    }

                    Integer playedNote = physicalKeyToMidi.remove(keyCode);
                    if (playedNote != null) {
                        activeMidiNotes.remove(playedNote);
                        noteOFF(playedNote);
                        repaint();
                    }
                }
            });
        }

        @Override
        protected void paintComponent(Graphics g) {
            super.paintComponent(g);
            Graphics2D g2 = (Graphics2D) g;
            g2.setRenderingHint(RenderingHints.KEY_ANTIALIASING, RenderingHints.VALUE_ANTIALIAS_ON);

            int panelWidth = getWidth();
            int panelHeight = getHeight();
            int pianoHeight = 160;
            int dropAreaHeight = panelHeight - pianoHeight;

            int totalWhiteKeys = 0;
            for (int note = PIANO_START_NOTE; note <= PIANO_END_NOTE; note++) {
                if (!isBlackKey[note % 12]) totalWhiteKeys++;
            }

            double whiteKeyWidth = (double) panelWidth / totalWhiteKeys;
            double blackKeyWidth = whiteKeyWidth * 0.6;
            
            int whiteKeyHeight = (int) (pianoHeight * 0.42);
            int blackKeyHeight = (int) (pianoHeight * 0.25);

            double currentX = 0;
            Map<Integer, Double> whiteKeyPositions = new HashMap<>();
            Map<Integer, Double> noteXPositions = new HashMap<>();

            for (int note = PIANO_START_NOTE; note <= PIANO_END_NOTE; note++) {
                if (!isBlackKey[note % 12]) {
                    whiteKeyPositions.put(note, currentX);
                    noteXPositions.put(note, currentX + (whiteKeyWidth / 2.0));
                    currentX += whiteKeyWidth;
                }
            }
            for (int note = PIANO_START_NOTE; note <= PIANO_END_NOTE; note++) {
                if (isBlackKey[note % 12]) {
                    Double prevWhiteX = whiteKeyPositions.get(note - 1);
                    if (prevWhiteX != null) {
                        double bx = prevWhiteX + whiteKeyWidth;
                        noteXPositions.put(note, bx);
                    }
                }
            }

            // --- 1. 탑다운 리듬게임 노트 낙하 렌더링 ---
            if (isMidiPlaying) {
                long currentMs = tickToMs(midiCurrentTick);
                long viewWindow = viewWindowMs; // 슬라이더로 조절되는 가시 거리(ms)

                for (MidiNoteEvent ev : midiNoteEvents) {
                    if (ev.endMs >= currentMs && ev.startMs <= currentMs + viewWindow) {
                        Double nx = noteXPositions.get(ev.noteNumber);
                        if (nx != null) {
                            double progress = (double)(ev.startMs - currentMs) / viewWindow;
                            int noteY = (int)(dropAreaHeight * (1.0 - progress));
                            int noteH = Math.max(8, (int)(((ev.endMs - ev.startMs) / (double)viewWindow) * dropAreaHeight));
                            int noteW = isBlackKey[ev.noteNumber % 12] ? (int)(blackKeyWidth * 0.8) : (int)(whiteKeyWidth * 0.8);

                            boolean isPlayable = isKeyMapped(ev.noteNumber);
                            if (isPlayable) {
                                g2.setColor(new Color(56, 189, 248)); // 사용자 매핑 노트 (하늘색)
                            } else {
                                g2.setColor(new Color(168, 85, 247, 180)); // 자동 연주 노트 (보라색)
                            }
                            g2.fillRect((int)(nx - noteW / 2), noteY - noteH, noteW, noteH);
                        }
                    }
                }
            } else {
                g2.setColor(new Color(161, 161, 170));
                g2.setFont(new Font("Malgun Gothic", Font.BOLD, 13));
                String guideText = "💡 [MIDI 불러오기] 버튼을 눌러 연주 파일(.mid)을 로드하세요. ([F1] 가이드)";
                int stringWidth = g2.getFontMetrics().stringWidth(guideText);
                g2.drawString(guideText, (panelWidth - stringWidth) / 2, dropAreaHeight / 2);
            }

            // --- 2. 88건반 전체 렌더링 ---
            g2.translate(0, dropAreaHeight);

            // White Keys
            currentX = 0;
            for (int note = PIANO_START_NOTE; note <= PIANO_END_NOTE; note++) {
                if (!isBlackKey[note % 12]) {
                    int x = (int) Math.round(currentX);
                    int w = (int) Math.round(currentX + whiteKeyWidth) - x;

                    boolean isPlayable = isKeyMapped(note); 
                    boolean isActive = activeMidiNotes.contains(note);

                    if (isActive) {
                        g2.setColor(new Color(249, 115, 22));
                    } else if (isPlayable) {
                        g2.setColor(Color.WHITE);
                    } else {
                        g2.setColor(new Color(50, 50, 55));
                    }

                    g2.fillRect(x, 0, w - 1, whiteKeyHeight);
                    g2.setColor(new Color(39, 39, 42));
                    g2.drawRect(x, 0, w - 1, whiteKeyHeight);

                    if (note % 12 == 0) {
                        g2.setColor(new Color(161, 161, 170));
                        g2.setFont(new Font("Malgun Gothic", Font.BOLD, 10));
                        g2.drawString("C" + (note / 12 - 1), x + 2, whiteKeyHeight + 18);
                    }

                    if (isPlayable) {
                        String keyLabel = getMappedKeyLabel(note);
                        if (keyLabel != null) {
                            g2.setColor(isActive ? Color.WHITE : new Color(15, 23, 42));
                            g2.setFont(new Font("Consolas", Font.BOLD, 10));
                            g2.drawString(keyLabel, x + (w / 2) - 4, whiteKeyHeight - 6);
                        }
                    }
                    currentX += whiteKeyWidth;
                }
            }

            // Black Keys
            for (int note = PIANO_START_NOTE; note <= PIANO_END_NOTE; note++) {
                if (isBlackKey[note % 12]) {
                    Double prevWhiteX = whiteKeyPositions.get(note - 1);
                    if (prevWhiteX != null) {
                        int x = (int) Math.round(prevWhiteX + whiteKeyWidth - (blackKeyWidth / 2.0));
                        int w = (int) Math.round(blackKeyWidth);

                        boolean isPlayable = isKeyMapped(note); 
                        boolean isActive = activeMidiNotes.contains(note);

                        if (isActive) {
                            g2.setColor(new Color(234, 88, 12)); 
                        } else if (isPlayable) {
                            g2.setColor(new Color(28, 28, 32));
                        } else {
                            g2.setColor(new Color(15, 15, 18));
                        }

                        g2.fillRect(x, 0, w, blackKeyHeight);
                        g2.setColor(Color.BLACK);
                        g2.drawRect(x, 0, w, blackKeyHeight);

                        if (isPlayable) {
                            String keyLabel = getMappedKeyLabel(note);
                            if (keyLabel != null) {
                                g2.setColor(isActive ? Color.WHITE : new Color(200, 200, 200));
                                g2.setFont(new Font("Consolas", Font.BOLD, 9));
                                g2.drawString(keyLabel, x + (w / 2) - 3, blackKeyHeight - 6);
                            }
                        }
                    }
                }
            }
            g2.translate(0, -dropAreaHeight);
        }
    }

    private void setFrame() {
        setLayout(new BorderLayout());

        JPanel topPanel = new JPanel(new FlowLayout(FlowLayout.LEFT, 10, 8));
        topPanel.setBackground(new Color(39, 39, 42));

        JLabel label = new JLabel("MIDI 장치:");
        label.setForeground(Color.WHITE);
        label.setFont(new Font("Malgun Gothic", Font.BOLD, 12));

        midiDeviceComboBox = new JComboBox<>();
        midiDeviceComboBox.setPreferredSize(new Dimension(180, 26));
        midiDeviceComboBox.setFocusable(false);

        midiDeviceComboBox.addActionListener(e -> {
            MidiDeviceItem selectedItem = (MidiDeviceItem) midiDeviceComboBox.getSelectedItem();
            if (selectedItem != null) {
                switchMidiDevice(selectedItem.getInfo());
            }
            if (pianoPanel != null) pianoPanel.requestFocusInWindow();
        });

        JButton refreshBtn = new JButton("새로고침");
        refreshBtn.setFocusable(false);
        JButton loadMidiBtn = new JButton("MIDI 불러오기");
        loadMidiBtn.setFocusable(false);

        refreshBtn.addActionListener(e -> {
            refreshMidiDevices();
            if (pianoPanel != null) pianoPanel.requestFocusInWindow();
        });

        loadMidiBtn.addActionListener(e -> {
            loadMidiFile();
        });

        // --- BPM 배속 슬라이더 (0.5x ~ 2.0x) ---
        JLabel speedLabel = new JLabel("BPM 배속:");
        speedLabel.setForeground(Color.WHITE);
        speedSlider = new JSlider(50, 200, 100); // 50% ~ 200%
        speedSlider.setPreferredSize(new Dimension(100, 25));
        speedSlider.setFocusable(false);
        speedSlider.setBackground(new Color(39, 39, 42));
        speedSlider.addChangeListener(e -> {
            bpmMultiplier = speedSlider.getValue() / 100.0;
            updateStatus();
        });

        // --- 스크롤 속도(낙하 거리) 슬라이더 ---
        JLabel scrollLabel = new JLabel("낙하속도:");
        scrollLabel.setForeground(Color.WHITE);
        scrollSlider = new JSlider(1000, 6000, 3000); // 1초 ~ 6초 가시 범위
        scrollSlider.setPreferredSize(new Dimension(100, 25));
        scrollSlider.setFocusable(false);
        scrollSlider.setBackground(new Color(39, 39, 42));
        scrollSlider.addChangeListener(e -> {
            // 값이 작을수록 빠르게 떨어짐 (가시 시간이 짧아짐)
            viewWindowMs = 7000 - scrollSlider.getValue();
        });

        statusInfoLabel = new JLabel("상태 대기 중");
        statusInfoLabel.setForeground(new Color(226, 232, 240));
        statusInfoLabel.setFont(new Font("Malgun Gothic", Font.PLAIN, 12));

        topPanel.add(label);
        topPanel.add(midiDeviceComboBox);
        topPanel.add(refreshBtn);
        topPanel.add(loadMidiBtn);
        topPanel.add(speedLabel);
        topPanel.add(speedSlider);
        topPanel.add(scrollLabel);
        topPanel.add(scrollSlider);
        topPanel.add(statusInfoLabel);

        add(topPanel, BorderLayout.NORTH);
        add(pianoPanel, BorderLayout.CENTER);

        setDefaultCloseOperation(JFrame.EXIT_ON_CLOSE);
        setSize(1350, 720);
        setLocationRelativeTo(null);
        setVisible(true);

        SwingUtilities.invokeLater(() -> {
            if (pianoPanel != null) pianoPanel.requestFocusInWindow();
        });
    }

    public static void main(String[] args) { 
        SwingUtilities.invokeLater(() -> new Main()); 
    }
}