import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenEntry
import ProvableZdr.Llama2c.BuildTokenizer.Machine.ReadEntry

/-! Blocks 2–6 of `build_tokenizer`, from the scores malloc's return
(`TablesBack`) to the public `fopen` entry, as a 69-instruction timer-aware
span. Expiries are moved before block 2 onto the retimed store `k`; blocks 2–6
then store the scores pointer, `sorted = 0`, the 32 byte-table vectors, and
the CALL's return word `0x404402` into `k`, yielding `openedMem v k`. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Img
open Composition.CallLegs.LocalExpiry Build.BytePieces

set_option maxRecDepth 16000

/-- Blocks 2–6 together run 69 instructions to the public `fopen` entry. -/
theorem openSteps (v : Regs) (m : KernelData) (room : Room m (Llama2c.word v 5))
    (wr : Writable image.code m (Build.slot v) 8) :
    ∃ w, OpenArgs v w ∧
      Thread.enterFn image "fopen" w (openedMem v m) (Build.frames 7 0x404402 entryStack) =
        some (fopenTarget w (openedMem v m)) ∧
      StepsN image 69 (openThread v m) (fopenTarget w (openedMem v m)) := by
  obtain ⟨v3, v4, v5, v6, w, s2, s3, s4, s5, s6, entered, args⟩ := openProgram v m room wr
  exact ⟨w, args, entered, s2.trans (s3.trans (s4.trans (s5.trans s6)))⟩

/-- After all 69 instructions the thread is the `fopen` entry on `openedMem v m`. -/
theorem openEnd {v m t} (room : Room m (Llama2c.word v 5))
    (wr : Writable image.code m (Build.slot v) 8)
    (path : StepsN image 69 (openThread v m) t) :
    ∃ w, OpenArgs v w ∧ t = fopenTarget w (openedMem v m) ∧
      Thread.enterFn image "fopen" w (openedMem v m) (Build.frames 7 0x404402 entryStack) = some t := by
  obtain ⟨w, args, entered, walk⟩ := openSteps v m room wr
  have rest := Musl.Fmt.Scan.stepsPrefix' path walk (Nat.le_refl _)
  simp only [Nat.sub_self] at rest
  cases rest
  exact ⟨w, args, rfl, entered⟩

theorem openNext {v m t j} (room : Room m (Llama2c.word v 5))
    (wr : Writable image.code m (Build.slot v) 8)
    (path : StepsN image j (openThread v m) t) (lt : j < 69) : ∃ t', t.step image = .next t' := by
  obtain ⟨w, _, _, walk⟩ := openSteps v m room wr
  exact firstInstruction (Musl.Fmt.Scan.stepsPrefix' path walk (by omega)) (by omega)

/-- Timer expiries keep the ROM sources and writable object ranges. -/
theorem openRoomTimers {p : BitVec 64} {a b : KernelData} (r : Room a p)
    (times : TimersExpired a b) : Room b p :=
  ⟨fun i => readableTimers (r.source i) times, fun i => writableTimers (r.dest i) times,
    writableTimers r.scores times, writableTimers r.sorted times⟩

/-- The facts at block 2 that the 69-instruction walk uses. -/
structure OpenSource (l : Launch) (entry : List Decision) (H₀ : HeapState)
    (x : State image) (v : Regs) : Prop where
  frame : ∃ ds J, TokFrame l entry H₀ ds J x.machine 72
  safe : Llama2c.Safe l.initial x.machine l.tid l.ports
  room : Room x.machine.external (Llama2c.word v 5)
  push : Writable image.code x.machine.external (Build.slot v) 8

theorem OpenSource.retimed {l entry H₀ x v k} (src : OpenSource l entry H₀ x v)
    (times : TimersExpired x.machine.external k) :
    KernelFacts l {x.machine with external := k} ∧
      Llama2c.Safe l.initial {x.machine with external := k} l.tid l.ports ∧
      Room k (Llama2c.word v 5) ∧ Writable image.code k (Build.slot v) 8 := by
  obtain ⟨ds, J, frame⟩ := src.frame
  have moved := frame.timers src.safe times
  exact ⟨moved.1.kernel, moved.2, openRoomTimers src.room times, writableTimers src.push times⟩

/-- A reached state of blocks 2–6 from block 2's state `x` and registers `v`. -/
def OpenPos (l : Launch) (start : List Decision) (x : State image) (v : Regs)
    (now : List Decision) (y : State image) : Prop :=
  (∃ p, now = start ++ p ∧ OutsidePrefix l start p) ∧ atPrefix l now = y.machine ∧
  ∃ k t j, TimersExpired x.machine.external k ∧ StepsN image j (openThread v k) t ∧ j ≤ 69 ∧
    AtThread l.tid y t ∧ OnlyTask y.machine l.tid

private theorem storedOpen {v k t j} {y : State image} {tid} (path : StepsN image j (openThread v k) t)
    (active : AtThread tid y t) : y.machine.external = {k with backing := y.machine.external.backing} := by
  rw [←active.relation.store]
  exact stepsN_store path

theorem OpenPos.inside {l entry H₀ start x v now y u} (src : OpenSource l entry H₀ x v)
    (h : OpenPos l start x v now y) (run : Running y l.tid u) (away : Thread.pc image u ≠ some fopenEntry) :
    ∃ k t j, TimersExpired x.machine.external k ∧ StepsN image j (openThread v k) t ∧ j < 69 ∧
      AtThread l.tid y t ∧ OnlyTask y.machine l.tid ∧ u = t := by
  obtain ⟨_, _, k, t, j, times, path, le, active, only⟩ := h
  have same := runningUnique run active.running
  subst same
  refine ⟨k, u, j, times, path, ?_, active, only, rfl⟩
  rcases Nat.lt_or_ge j 69 with lt | ge
  · exact lt
  · obtain rfl : j = 69 := by omega
    obtain ⟨_, _, room, push⟩ := src.retimed times
    obtain ⟨w, _, rfl, _⟩ := openEnd room push path
    exact (away rfl).elim

theorem OpenPos.physical {l entry H₀ x v k t j} {y : State image} (src : OpenSource l entry H₀ x v)
    (times : TimersExpired x.machine.external k) (path : StepsN image j (openThread v k) t) (lt : j < 69)
    (active : AtThread l.tid y t) :
    t.fn = "build_tokenizer" ∧ Spec.Llama2c.Safe l.initial y.machine l.tid l.ports ∧
      (∀ id, y.machine.external.socket? id = none) ∧ NoExternalZombie y.machine.external := by
  obtain ⟨kernel, safe, room, push⟩ := src.retimed times
  have mem := storedOpen path active
  obtain ⟨fn, _, _, files⟩ := openInside room push kernel.filesApart path lt
  refine ⟨fn, safeBacking safe mem (by rw [←active.relation.store]; exact files.2.2), fun id => ?_, ?_⟩
  · rw [mem]; exact kernel.socketAbsent id
  · obtain ⟨_, _, staged, _, _⟩ := kernel.staged
    exact staged.zombies.of_processes (by rw [mem])

theorem OpenPos.notBack {l entry H₀ start x v now y} (src : OpenSource l entry H₀ x v)
    (h : OpenPos l start x v now y) (s₀ : KernelState) (done_ : RowStop l .tokenizer s₀ y.machine) : False := by
  have rip : (Machine.ThreadContext.capture y.machine).RIP = 0x401220 := done_.1.1.1.rip
  obtain ⟨_, state, k, t, j, times, path, le, active, only⟩ := h
  rcases Nat.lt_or_ge j 69 with lt | ge
  · obtain ⟨kernel, _, room, push⟩ := src.retimed times
    have fn := (openInside room push kernel.filesApart path lt).1
    exact builderNotAtBack active state.symm fn (state ▸ rip)
  · obtain rfl : j = 69 := by omega
    obtain ⟨_, _, room, push⟩ := src.retimed times
    obtain ⟨w, _, rfl, _⟩ := openEnd room push path
    have at_ := ripOfPc active.agrees active.running
      (show Thread.pc image (fopenTarget w (openedMem v k)) = some fopenEntry from rfl)
    rw [at_] at rip
    exact absurd rip (by decide +kernel)

/-- The blocks-2–6 span, handing over at the public `fopen` entry. -/
noncomputable def openSpan {l entry H₀ x v} (src : OpenSource l entry H₀ x v) (start : List Decision) :
    Span l instrs .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) fopenEntry where
  holds := OpenPos l start x v
  physical h := h.2.1
  safe h run away := by
    obtain ⟨k, t, j, times, path, lt, active, _, rfl⟩ := h.inside src run away
    exact (OpenPos.physical src times path lt active).2.1
  network h run away id event := by
    obtain ⟨k, t, j, times, path, lt, active, _, rfl⟩ := h.inside src run away
    exact engine_network_absent id event ((OpenPos.physical src times path lt active).2.2.1 id)
  zombies h run away := by
    obtain ⟨k, t, j, times, path, lt, active, _, rfl⟩ := h.inside src run away
    exact (OpenPos.physical src times path lt active).2.2.2
  sites h _ run away := by
    obtain ⟨k, t, j, times, path, lt, active, _, rfl⟩ := h.inside src run away
    exact builderSiteFacts active h.2.1.symm (OpenPos.physical src times path lt active).1
  boundary h done_ := (h.notBack src _ done_).elim
  keepRun := by
    intro now y z i u h _ run away go
    obtain ⟨k, t, j, times, path, lt, active, only, rfl⟩ := h.inside src run away
    obtain ⟨⟨p, rfl, outside⟩, state, _⟩ := h
    obtain ⟨_, _, room, push⟩ := src.retimed times
    have fn := (OpenPos.physical src times path lt active).1
    obtain ⟨t', step⟩ := openNext room push path lt
    obtain ⟨after_, alone⟩ := active.afterRun only step go
    have away' := builderRequestNone active state.symm fn
    obtain ⟨outside', state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    exact ⟨⟨p ++ [.run i], by rw [List.append_assoc], outside'⟩, by rw [List.append_assoc]; exact state',
      k, t', j + 1, times, path.trans (.succ step (.zero _)), by omega, after_, alone⟩
  keepSchedule := by
    intro now y d u h _ run away go
    obtain ⟨k, t, j, times, path, lt, active, only, rfl⟩ := h.inside src run away
    obtain ⟨⟨p, rfl, outside⟩, state, _⟩ := h
    have fn := (OpenPos.physical src times path lt active).1
    have away' := builderRequestNone active state.symm fn
    obtain ⟨outside', state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    exact ⟨⟨p ++ [.schedule d], by rw [List.append_assoc], outside'⟩, by rw [List.append_assoc]; exact state',
      k, u, j, times, path, by omega, active, only⟩
  keepTrigger := by
    intro now y z fl a u h _ run away go
    obtain ⟨k, t, j, times, path, lt, active, only, rfl⟩ := h.inside src run away
    obtain ⟨⟨p, rfl, outside⟩, state, _⟩ := h
    obtain ⟨kernel, _, room, push⟩ := src.retimed times
    have fn := (OpenPos.physical src times path lt active).1
    have away' := builderRequestNone active state.symm fn
    obtain ⟨outside', state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    rcases active.agrees.trigger_every fl a with no | ⟨opened, st, dl, tm, found, kind, armed, go', _⟩
    · rw [go] at no; cases no
    rw [go'] at go
    cases go
    have same : y.machine.external.openFiles = k.openFiles := by rw [storedOpen path active]
    have path' := expiredPath path (fun pre short => (openInside room push kernel.filesApart pre (by omega)).2.1) fl st dl tm
    have runs : Running (expiredState y fl st dl tm) l.tid (u.withStore (expiredKernel u.cursor.store fl st dl tm)) := by
      rw [active.relation.store]; exact active.running.expired ..
    exact ⟨⟨p ++ [.trigger fl a], by rw [List.append_assoc], outside'⟩, by rw [List.append_assoc]; exact state',
      _, _, j, times.appendExpiry tm (same ▸ found) kind armed, path', by omega,
      ⟨active.agrees.expired fl st dl tm, runs⟩, onlyTask_expiredKernel only fl st dl tm⟩
  decode := by
    intro now y z i u h _ run away go
    obtain ⟨k, t, j, times, path, lt, active, _, rfl⟩ := h.inside src run away
    refine ⟨by simp [Composition.callAt], ?_⟩
    intro q member
    obtain rfl := List.mem_singleton.mp member
    exact builderDecoded active (OpenPos.physical src times path lt active).1

/-- From block 2, blocks 2–6 run 69 instructions to the public `fopen` entry;
    the caller continues there with any reached position. -/
theorem openWalk {l entry H₀ start x v} (src : OpenSource l entry H₀ x v)
    (ex : (Ladder.trace P l.initial start).ending = .exhausted) (state : atPrefix l start = x.machine)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (openThread v x.machine.external))
    (only : OnlyTask x.machine l.tid) {b : Nat}
    (next : ∀ {now y th}, OpenPos l start x v now y → Agrees instrs.lifting y → Running y l.tid th →
      OnlyTask y.machine l.tid → Thread.pc image th = some fopenEntry →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) now y.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) start x.machine
      (b + (69 + armedCount x.machine.external)) := by
  have apart := (src.retimed (.refl _)).1.filesApart
  obtain ⟨w, _, _, walk⟩ := openSteps v x.machine.external src.room src.push
  have held : OpenPos l start x v start x :=
    ⟨⟨[], by simp, OutsidePrefix.start ex⟩, state, x.machine.external, _, 0, .refl _, .zero _, by omega, ⟨ag, run⟩, only⟩
  have walk' := Walk.ofSteps walk (fun pre short => (openInside src.room src.push apart pre short).2.1)
  exact (openSpan src start).indexedThen next _ ⟨_, _, held, ag, run, only, walk', rfl⟩ (Nat.le_refl _)

/-- What the walk delivers at the public `fopen` entry: the retimed store `k`,
    the `OpenArgs`, and the entered `fopen` thread on `openedMem v k`. -/
theorem OpenPos.atEntry {l entry H₀ start x v now y th} (src : OpenSource l entry H₀ x v)
    (h : OpenPos l start x v now y) (run : Running y l.tid th) (pc : Thread.pc image th = some fopenEntry) :
    ∃ p k w, now = start ++ p ∧ OutsidePrefix l start p ∧ atPrefix l now = y.machine ∧
      TimersExpired x.machine.external k ∧ OpenArgs v w ∧
      y.machine.external = openedMem v k ∧
      th = fopenTarget w (openedMem v k) ∧
      Thread.enterFn image "fopen" w (openedMem v k) (Build.frames 7 0x404402 entryStack) = some th ∧
      AtThread l.tid y th ∧ OnlyTask y.machine l.tid := by
  obtain ⟨⟨p, rfl, outside⟩, state, k, t, j, times, path, le, active, only⟩ := h
  have same := runningUnique run active.running
  subst same
  obtain ⟨kernel, _, room, push⟩ := src.retimed times
  rcases Nat.lt_or_ge j 69 with lt | ge
  · exact ((openInside room push kernel.filesApart path lt).2.2.1 pc).elim
  obtain rfl : j = 69 := by omega
  obtain ⟨w, args, rfl, entered⟩ := openEnd room push path
  exact ⟨p, k, w, rfl, outside, state, times, args, active.relation.store.symm, rfl, entered, active, only⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine
