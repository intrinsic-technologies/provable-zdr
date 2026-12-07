import ProvableZdr.Llama2c.BuildTokenizer.Machine.ScoresProgram
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableEntrySpan

/-! Block 1 of `build_tokenizer`, from the vocabulary malloc's return
(`VocabBack` at `0x40420f`) through the 3 instructions storing the vocabulary
pointer and calling `malloc(128000)`, to `ScoresEntry` at `0x40639d`. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng ScratchDepth.Interior Img Llama2c.Calls
open Composition.CallLegs.LocalExpiry

set_option maxRecDepth 16000

/-- Block 1 on a given store. -/
noncomputable abbrev scoresThread (v : Regs) (m : KernelData) : Thread KernelData :=
  Build.block 1 Fn.build_tokenizer.b1 v m entryStack

/-- The public `malloc` entered by block 1 (return word `0x40421b`). -/
noncomputable abbrev scoresTarget (w : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"malloc", 0, 0, ⟨w, Fn.malloc.b0 place_malloc, m⟩, Build.frames 2 0x40421b entryStack⟩

/-- Store after block 1's vocab-pointer write and CALL push. -/
noncomputable abbrev scoresMem (v : Regs) (m : KernelData) : KernelData :=
  Build.pushed v (memStore m (Llama2c.word v 5) (Llama2c.word v 0)) 0x40421b

/-- Block 1 runs 3 instructions to the public `malloc` entry. -/
theorem scoresSteps (v : Regs) (m : KernelData) (room : Build.Allocation.scores.room ⟨v, m⟩) :
    ∃ w, Build.Allocation.scores.args ⟨v, m⟩ w ∧
      Thread.enterFn image "malloc" w (scoresMem v m) (Build.frames 2 0x40421b entryStack) =
        some (scoresTarget w (scoresMem v m)) ∧
      StepsN image 3 (scoresThread v m) (scoresTarget w (scoresMem v m)) := by
  obtain ⟨w, call, args⟩ := Build.scoreMalloc v m entryStack room.1 room.2
  have fn : image.func "malloc" = some (Fn.malloc.ir place_malloc) := rfl
  have entered : Thread.enterFn image "malloc" w (scoresMem v m) (Build.frames 2 0x40421b entryStack) =
      some (scoresTarget w (scoresMem v m)) := by
    rw [Thread.enterFn_of_func fn, Thread.enter_of_func fn]; rfl
  rw [entered] at call
  have path := StepsN.of_blockStep (F := Fn.build_tokenizer.ir place_build_tokenizer) Build.lookup call
  have len : max 1 (((Fn.build_tokenizer.ir place_build_tokenizer).counts 1).length - 0) = 3 := by decide +kernel
  exact ⟨w, args, entered, len ▸ path⟩

theorem scoresEnd {v m t} (room : Build.Allocation.scores.room ⟨v, m⟩)
    (path : StepsN image 3 (scoresThread v m) t) :
    ∃ w, Build.Allocation.scores.args ⟨v, m⟩ w ∧ t = scoresTarget w (scoresMem v m) ∧
      Thread.enterFn image "malloc" w (scoresMem v m) (Build.frames 2 0x40421b entryStack) = some t := by
  obtain ⟨w, args, entered, walk⟩ := scoresSteps v m room
  have rest := Musl.Fmt.Scan.stepsPrefix' path walk (Nat.le_refl _)
  simp only [Nat.sub_self] at rest
  cases rest
  exact ⟨w, args, rfl, entered⟩

theorem scoresNext {v m t j} (room : Build.Allocation.scores.room ⟨v, m⟩)
    (path : StepsN image j (scoresThread v m) t) (lt : j < 3) : ∃ t', t.step image = .next t' := by
  obtain ⟨w, _, _, walk⟩ := scoresSteps v m room
  exact firstInstruction (Musl.Fmt.Scan.stepsPrefix' path walk (by omega)) (by omega)

private theorem b1Len : ((Fn.build_tokenizer.ir place_build_tokenizer).counts 1).length = 3 := by
  decide +kernel

private theorem mallocAvoided : avoidsAddr (0x40639d : BitVec 64) = true := by
  decide +kernel

/-- Strictly inside block 1, the thread is the builder's, expiry-local, away from `malloc`,
    and preserves file pages. -/
theorem scoresInside {v m t j} (apart : Basic.Space.FilesApart m)
    (path : StepsN image j (scoresThread v m) t) (lt : j < 3) :
    t.fn = "build_tokenizer" ∧ ExpiryLocal code t.cursor.body ∧ Thread.pc image t ≠ some 0x40639d ∧
      Files m t.cursor.store := by
  have inside : (scoresThread v m).index + j <
      ((Fn.build_tokenizer.ir place_build_tokenizer).counts (scoresThread v m).label).length := by
    change 0 + j < ((Fn.build_tokenizer.ir place_build_tokenizer).counts 1).length
    rw [b1Len]; omega
  obtain ⟨fn, _, _, loc⟩ := localInsideBlock path Build.lookup inside (Locality.b1 _ _)
  have fs := insideBlock path Build.lookup inside frontBodies.2 ⟨apart, rfl, fun _ _ _ _ => rfl⟩
  exact ⟨fn, loc, builderPcNe fn mallocAvoided, fs.2⟩

/-- The block-1 facts needed by the 3-step span. -/
structure ScoresSource (l : Launch) (entry : List Decision) (H₀ : HeapState)
    (x : State image) (v : Regs) : Prop where
  frame : ∃ ds J, TokFrame l entry H₀ ds J x.machine 72
  safe : Llama2c.Safe l.initial x.machine l.tid l.ports
  room : Build.Allocation.scores.room ⟨v, x.machine.external⟩

theorem ScoresSource.retimed {l entry H₀ x v k} (src : ScoresSource l entry H₀ x v)
    (times : TimersExpired x.machine.external k) :
    KernelFacts l {x.machine with external := k} ∧
      Llama2c.Safe l.initial {x.machine with external := k} l.tid l.ports ∧
      Build.Allocation.scores.room ⟨v, k⟩ := by
  obtain ⟨ds, J, frame⟩ := src.frame
  have moved := frame.timers src.safe times
  exact ⟨moved.1.kernel, moved.2, writableTimers src.room.1 times, writableTimers src.room.2 times⟩

/-- A reached state of block 1 from `x` and registers `v`. -/
def ScoresPos (l : Launch) (start : List Decision) (x : State image) (v : Regs)
    (now : List Decision) (y : State image) : Prop :=
  (∃ p, now = start ++ p ∧ OutsidePrefix l start p) ∧ atPrefix l now = y.machine ∧
  ∃ k t j, TimersExpired x.machine.external k ∧ StepsN image j (scoresThread v k) t ∧ j ≤ 3 ∧
    AtThread l.tid y t ∧ OnlyTask y.machine l.tid

private theorem storedScores {v k t j} {y : State image} {tid} (path : StepsN image j (scoresThread v k) t)
    (active : AtThread tid y t) : y.machine.external = {k with backing := y.machine.external.backing} := by
  rw [←active.relation.store]
  exact stepsN_store path

theorem ScoresPos.inside {l entry H₀ start x v now y u} (src : ScoresSource l entry H₀ x v)
    (h : ScoresPos l start x v now y) (run : Running y l.tid u) (away : Thread.pc image u ≠ some 0x40639d) :
    ∃ k t j, TimersExpired x.machine.external k ∧ StepsN image j (scoresThread v k) t ∧ j < 3 ∧
      AtThread l.tid y t ∧ OnlyTask y.machine l.tid ∧ u = t := by
  obtain ⟨_, _, k, t, j, times, path, le, active, only⟩ := h
  have same := runningUnique run active.running
  subst same
  refine ⟨k, u, j, times, path, ?_, active, only, rfl⟩
  rcases Nat.lt_or_ge j 3 with lt | ge
  · exact lt
  · obtain rfl : j = 3 := by omega
    obtain ⟨_, _, room⟩ := src.retimed times
    obtain ⟨w, _, rfl, _⟩ := scoresEnd room path
    exact (away rfl).elim

theorem ScoresPos.physical {l entry H₀ x v k t j} {y : State image} (src : ScoresSource l entry H₀ x v)
    (times : TimersExpired x.machine.external k) (path : StepsN image j (scoresThread v k) t) (lt : j < 3)
    (active : AtThread l.tid y t) :
    t.fn = "build_tokenizer" ∧ Spec.Llama2c.Safe l.initial y.machine l.tid l.ports ∧
      (∀ id, y.machine.external.socket? id = none) ∧ NoExternalZombie y.machine.external := by
  obtain ⟨kernel, safe, _⟩ := src.retimed times
  have mem := storedScores path active
  obtain ⟨fn, _, _, files⟩ := scoresInside kernel.filesApart path lt
  refine ⟨fn, safeBacking safe mem (by rw [←active.relation.store]; exact files.2.2), fun id => ?_, ?_⟩
  · rw [mem]; exact kernel.socketAbsent id
  · obtain ⟨_, _, staged, _, _⟩ := kernel.staged
    exact staged.zombies.of_processes (by rw [mem])

theorem ScoresPos.notBack {l entry H₀ start x v now y} (src : ScoresSource l entry H₀ x v)
    (h : ScoresPos l start x v now y) (s₀ : KernelState) (done_ : RowStop l .tokenizer s₀ y.machine) : False := by
  have rip : (Machine.ThreadContext.capture y.machine).RIP = 0x401220 := done_.1.1.1.rip
  obtain ⟨_, state, k, t, j, times, path, le, active, only⟩ := h
  rcases Nat.lt_or_ge j 3 with lt | ge
  · obtain ⟨kernel, _, _⟩ := src.retimed times
    have fn := (scoresInside kernel.filesApart path lt).1
    exact builderNotAtBack active state.symm fn (state ▸ rip)
  · obtain rfl : j = 3 := by omega
    obtain ⟨_, _, room⟩ := src.retimed times
    obtain ⟨w, _, rfl, _⟩ := scoresEnd room path
    have at_ := ripOfPc active.agrees active.running
      (show Thread.pc image (scoresTarget w (scoresMem v k)) = some 0x40639d from rfl)
    rw [at_] at rip
    exact absurd rip (by decide)

/-- The 3-instruction block-1 span, handing over at `0x40639d`. -/
noncomputable def scoresSpan {l entry H₀ x v} (src : ScoresSource l entry H₀ x v) (start : List Decision) :
    Span l instrs .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) 0x40639d where
  holds := ScoresPos l start x v
  physical h := h.2.1
  safe h run away := by
    obtain ⟨k, t, j, times, path, lt, active, _, rfl⟩ := h.inside src run away
    exact (ScoresPos.physical src times path lt active).2.1
  network h run away id event := by
    obtain ⟨k, t, j, times, path, lt, active, _, rfl⟩ := h.inside src run away
    exact engine_network_absent id event ((ScoresPos.physical src times path lt active).2.2.1 id)
  zombies h run away := by
    obtain ⟨k, t, j, times, path, lt, active, _, rfl⟩ := h.inside src run away
    exact (ScoresPos.physical src times path lt active).2.2.2
  sites h _ run away := by
    obtain ⟨k, t, j, times, path, lt, active, _, rfl⟩ := h.inside src run away
    exact builderSiteFacts active h.2.1.symm (ScoresPos.physical src times path lt active).1
  boundary h done_ := (h.notBack src _ done_).elim
  keepRun := by
    intro now y z i u h _ run away go
    obtain ⟨k, t, j, times, path, lt, active, only, rfl⟩ := h.inside src run away
    obtain ⟨⟨p, rfl, outside⟩, state, _⟩ := h
    obtain ⟨_, _, room⟩ := src.retimed times
    have fn := (ScoresPos.physical src times path lt active).1
    obtain ⟨t', step⟩ := scoresNext room path lt
    obtain ⟨after_, alone⟩ := active.afterRun only step go
    have away' := builderRequestNone active state.symm fn
    obtain ⟨outside', state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    exact ⟨⟨p ++ [.run i], by rw [List.append_assoc], outside'⟩, by rw [List.append_assoc]; exact state',
      k, t', j + 1, times, path.trans (.succ step (.zero _)), by omega, after_, alone⟩
  keepSchedule := by
    intro now y d u h _ run away go
    obtain ⟨k, t, j, times, path, lt, active, only, rfl⟩ := h.inside src run away
    obtain ⟨⟨p, rfl, outside⟩, state, _⟩ := h
    have fn := (ScoresPos.physical src times path lt active).1
    have away' := builderRequestNone active state.symm fn
    obtain ⟨outside', state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    exact ⟨⟨p ++ [.schedule d], by rw [List.append_assoc], outside'⟩, by rw [List.append_assoc]; exact state',
      k, u, j, times, path, by omega, active, only⟩
  keepTrigger := by
    intro now y z fl a u h _ run away go
    obtain ⟨k, t, j, times, path, lt, active, only, rfl⟩ := h.inside src run away
    obtain ⟨⟨p, rfl, outside⟩, state, _⟩ := h
    obtain ⟨kernel, _, _⟩ := src.retimed times
    have fn := (ScoresPos.physical src times path lt active).1
    have away' := builderRequestNone active state.symm fn
    obtain ⟨outside', state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    rcases active.agrees.trigger_every fl a with no | ⟨opened, st, dl, tm, found, kind, armed, go', _⟩
    · rw [go] at no; cases no
    rw [go'] at go
    cases go
    have same : y.machine.external.openFiles = k.openFiles := by rw [storedScores path active]
    have path' := expiredPath path (fun pre short => (scoresInside kernel.filesApart pre (by omega)).2.1) fl st dl tm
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
    exact builderDecoded active (ScoresPos.physical src times path lt active).1

/-- Run block 1 to the score malloc's entry (`0x40639d`). -/
theorem scoresWalk {l entry H₀ start x v} (src : ScoresSource l entry H₀ x v)
    (ex : (Ladder.trace P l.initial start).ending = .exhausted) (state : atPrefix l start = x.machine)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (scoresThread v x.machine.external))
    (only : OnlyTask x.machine l.tid) {b : Nat}
    (next : ∀ {now y th}, ScoresPos l start x v now y → Agrees instrs.lifting y → Running y l.tid th →
      OnlyTask y.machine l.tid → Thread.pc image th = some 0x40639d →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) now y.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) start x.machine
      (b + (3 + armedCount x.machine.external)) := by
  have apart := (src.retimed (.refl _)).1.filesApart
  obtain ⟨w, _, _, walk⟩ := scoresSteps v x.machine.external src.room
  have held : ScoresPos l start x v start x :=
    ⟨⟨[], by simp, OutsidePrefix.start ex⟩, state, x.machine.external, _, 0, .refl _, .zero _, by omega, ⟨ag, run⟩, only⟩
  have walk' := Walk.ofSteps walk (fun pre short => (scoresInside apart pre short).2.1)
  exact (scoresSpan src start).indexedThen next _ ⟨_, _, held, ag, run, only, walk', rfl⟩ (Nat.le_refl _)

theorem ScoresPos.atEntry {l entry H₀ start x v now y th} (src : ScoresSource l entry H₀ x v)
    (h : ScoresPos l start x v now y) (run : Running y l.tid th) (pc : Thread.pc image th = some 0x40639d) :
    ∃ p k w, now = start ++ p ∧ OutsidePrefix l start p ∧ atPrefix l now = y.machine ∧
      TimersExpired x.machine.external k ∧ Build.Allocation.scores.args ⟨v, k⟩ w ∧
      y.machine.external = scoresMem v k ∧
      th = scoresTarget w (scoresMem v k) ∧
      StepsN image 3 (scoresThread v k) th ∧
      AtThread l.tid y th ∧ OnlyTask y.machine l.tid := by
  obtain ⟨⟨p, rfl, outside⟩, state, k, t, j, times, path, le, active, only⟩ := h
  have same := runningUnique run active.running
  subst same
  obtain ⟨kernel, _, room⟩ := src.retimed times
  rcases Nat.lt_or_ge j 3 with lt | ge
  · exact ((scoresInside kernel.filesApart path lt).2.2.1 pc).elim
  obtain rfl : j = 3 := by omega
  obtain ⟨w, args, rfl, _⟩ := scoresEnd room path
  exact ⟨p, k, w, rfl, outside, state, times, args, active.relation.store.symm, rfl, path, active, only⟩

private theorem shiftedSteps {n : Nat} {t₁ u₁ t₂ : Thread KernelData}
    (sh : Shifted t₁ t₂) (walk : StepsN image n t₁ u₁)
    (loc : ∀ {j mid}, j < n → StepsN image j t₁ mid → ExpiryLocal image.code mid.cursor.body) :
    ∃ u₂, StepsN image n t₂ u₂ ∧ Shifted u₁ u₂ := by
  induction walk generalizing t₂ with
  | zero => exact ⟨t₂, .zero _, sh⟩
  | @succ n a b c first rest ih =>
    have loc0 : ExpiryLocal image.code a.cursor.body := loc (Nat.zero_lt_succ n) (.zero a)
    obtain ⟨b₂, step₂, sh'⟩ := sh.next loc0 first
    obtain ⟨u₂, rest₂, shFin⟩ := ih sh' (fun hj pre => loc (Nat.succ_lt_succ hj) (.succ first pre))
    exact ⟨u₂, .succ step₂ rest₂, shFin⟩

/-! ### Frame across block 1's two stores (`(word v 5, 8)` and `(slot v, 8)`) -/

private theorem scoresRangeGeometry {m : KernelData} {S : BitVec 64} {v : Regs}
    (w : Window m (S + 8 + 968) 32712 56)
    (v4 : Llama2c.word v 4 = S - BitVec.ofNat 64 72) (v5 : Llama2c.word v 5 = S + 8 + 368)
    {x : Range} (hx : x ∈ ([(Llama2c.word v 5, 8), (Build.slot v, 8)] : List Range)) :
    InWindow (S + 8 + 968) 32712 56 x ∧ x.1.toNat + x.2 ≤ Memory.userLimit ∧
    ((x.1.toNat = (S + 8 + 968).toNat - 600 ∧ x.2 = 8) ∨
     (x.1.toNat = (S + 8 + 968).toNat - 1056 ∧ x.2 = 8)) := by
  have low := w.low
  have high := w.high
  have objEq : Llama2c.word v 5 = (S + 8 + 968) - BitVec.ofNat 64 600 := by rw [v5]; bv_omega
  have slotEq : Build.slot v = (S + 8 + 968) - BitVec.ofNat 64 1056 := by
    change Llama2c.word v 4 - 8 = _; rw [v4]; bv_omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have pos := w.at_ (k := 600) (by decide)
    rw [←objEq] at pos
    exact ⟨⟨600, by decide, by change 8 ≤ 600 + 56; decide, objEq⟩, by dsimp only; rw [pos]; omega,
      .inl ⟨pos, rfl⟩⟩
  · have pos := w.at_ (k := 1056) (by decide)
    rw [←slotEq] at pos
    exact ⟨⟨1056, by decide, by change 8 ≤ 1056 + 56; decide, slotEq⟩, by dsimp only; rw [pos]; omega,
      .inr ⟨pos, rfl⟩⟩

private theorem frameKeepScores {l H} {s₀ : KernelState} {m m' : KernelData} {v : Regs}
    (slot : TokenizerSlot l H s₀) (w : Window m (reg s₀ .rsp + 8 + 968) 32712 56)
    (v4 : Llama2c.word v 4 = reg s₀ .rsp - BitVec.ofNat 64 72)
    (v5 : Llama2c.word v 5 = reg s₀ .rsp + 8 + 368)
    (fr : KeptBytes m m' [(Llama2c.word v 5, 8), (Build.slot v, 8)]) :
    BytesKept m m' (frameKeep s₀) := by
  have hU : Memory.userLimit = 2 ^ 47 := rfl
  have e1 : reg s₀ .rsp + 8 = (reg s₀ .rsp + 8 + 968) - BitVec.ofNat 64 968 := by bv_omega
  have e2 : reg s₀ .rsp + 8 + 912 = (reg s₀ .rsp + 8 + 968) - BitVec.ofNat 64 56 := by bv_omega
  have e3 : reg s₀ .rsp + 8 - 1729 = (reg s₀ .rsp + 8 + 968) - BitVec.ofNat 64 2697 := by bv_omega
  have e4 : reg s₀ .rsp + 8 - 1217 = (reg s₀ .rsp + 8 + 968) - BitVec.ofNat 64 2185 := by bv_omega
  have n1 := w.at_ (k := 968) (by decide)
  have n2 := w.at_ (k := 56) (by decide)
  have n3 := w.at_ (k := 2697) (by decide)
  have n4 := w.at_ (k := 2185) (by decide)
  rw [←e1] at n1; rw [←e2] at n2; rw [←e3] at n3; rw [←e4] at n4
  have low := w.low
  have top : (reg s₀ .rsp + 8 + 968).toNat + 56 ≤ 2 ^ 47 - 4096 := slot.top
  have floor : 0x419000 ≤ (reg s₀ .rsp + 8 + 968).toNat - 32712 := slot.layout.stackBase
  have high : (reg s₀ .rsp + 8 + 968).toNat ≤ (memLoad s₀.external (reg s₀ .rsp + 8 + 8) 64).toNat := slot.argvHigh
  have read := slot.mode.argument.2.1.1
  rw [show ProvableZdr.Llama2c.Main.Mode.Test.chat.bytes.length + 1 = 5 by decide +kernel, hU] at read
  intro r hr i hi
  have apartR : r.1.toNat + r.2 ≤ Memory.userLimit ∧
      ∀ x ∈ ([(Llama2c.word v 5, 8), (Build.slot v, 8)] : List Range), NumDisjoint r x := by
    have geom (x : Range) (hx : x ∈ ([(Llama2c.word v 5, 8), (Build.slot v, 8)] : List Range)) :=
      scoresRangeGeometry w v4 v5 hx
    simp only [frameKeep, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by dsimp only; rw [hU, n1]; omega, fun x hx => ?_⟩
      obtain ⟨_, _, ⟨xlo, xsz⟩ | ⟨xlo, xsz⟩⟩ := geom x hx <;> unfold NumDisjoint <;> dsimp only <;> rw [n1] <;> omega
    · refine ⟨by dsimp only; rw [hU, n2]; omega, fun x hx => ?_⟩
      obtain ⟨_, _, ⟨xlo, xsz⟩ | ⟨xlo, xsz⟩⟩ := geom x hx <;> unfold NumDisjoint <;> dsimp only <;> rw [n2] <;> omega
    · refine ⟨by dsimp only; rw [hU]; exact read, fun x hx => ?_⟩
      obtain ⟨_, _, ⟨xlo, xsz⟩ | ⟨xlo, xsz⟩⟩ := geom x hx <;> unfold NumDisjoint <;> dsimp only <;> omega
    · have lit : (ProvableZdr.Llama2c.Main.Mode.Test.generate.literal).toNat = 0x4130ed := rfl
      refine ⟨by dsimp only; rw [hU, lit]; omega, fun x hx => ?_⟩
      obtain ⟨_, _, ⟨xlo, xsz⟩ | ⟨xlo, xsz⟩⟩ := geom x hx <;> unfold NumDisjoint <;> dsimp only <;> rw [lit] <;> omega
    · have lit : (ProvableZdr.Llama2c.Main.Mode.Test.chat.literal).toNat = 0x413104 := rfl
      refine ⟨by dsimp only; rw [hU, lit]; omega, fun x hx => ?_⟩
      obtain ⟨_, _, ⟨xlo, xsz⟩ | ⟨xlo, xsz⟩⟩ := geom x hx <;> unfold NumDisjoint <;> dsimp only <;> rw [lit] <;> omega
    · refine ⟨by dsimp only; rw [hU, n3]; omega, fun x hx => ?_⟩
      obtain ⟨_, _, ⟨xlo, xsz⟩ | ⟨xlo, xsz⟩⟩ := geom x hx <;> unfold NumDisjoint <;> dsimp only <;> rw [n3] <;> omega
    · refine ⟨by dsimp only; rw [hU, n4]; omega, fun x hx => ?_⟩
      obtain ⟨_, _, ⟨xlo, xsz⟩ | ⟨xlo, xsz⟩⟩ := geom x hx <;> unfold NumDisjoint <;> dsimp only <;> rw [n4] <;> omega
  obtain ⟨rhi, rdisj⟩ := apartR
  have pos : (r.1 + BitVec.ofNat 64 i).toNat = r.1.toNat + i := toNat_add_ofNat rhi hi
  apply fr.bytes _ (by rw [pos]; omega)
  intro x hx
  have xhi := (scoresRangeGeometry w v4 v5 hx).2.1
  apply w.injective.apart (by rw [pos]; omega) xhi
  rcases rdisj x hx with left | right
  · exact .inl (by dsimp only at left ⊢; rw [pos]; omega)
  · exact .inr (by dsimp only at right ⊢; rw [pos]; omega)

private theorem frameWordKeptScores {s s' : KernelState} {S : BitVec 64} {v : Regs} {d val : Nat}
    (w : Window s.external (S + 8 + 968) 32712 56)
    (v4 : Llama2c.word v 4 = S - BitVec.ofNat 64 72) (v5 : Llama2c.word v 5 = S + 8 + 368)
    (fr : KeptBytes s.external s'.external [(Llama2c.word v 5, 8), (Build.slot v, 8)])
    (small : d ≤ 48) (fits : val < 2 ^ 64) (sp : (S + 8 + 968).toNat + 56 ≤ AddressSpace.userAddressLimit)
    (word : Composition.Word s (S - BitVec.ofNat 64 d) 8 val) : Composition.Word s' (S - BitVec.ofNat 64 d) 8 val := by
  have addr : S - BitVec.ofNat 64 d = (S + 8 + 968) - BitVec.ofNat 64 (976 + d) := by
    rw [BitVec.ofNat_add]; bv_omega
  rw [addr] at word ⊢
  have read := w.readAt (k := 976 + d) (n := 8) (by omega) (by omega)
  have pos := w.at_ (k := 976 + d) (by omega)
  have low := w.low
  apply keepPhysicalWord fits read (fr.readable read) (by rw [pos]; omega) _ word
  apply fr.load read.1
  intro x hx
  obtain ⟨_, xhi, ⟨xlo, xsz⟩ | ⟨xlo, xsz⟩⟩ := scoresRangeGeometry w v4 v5 hx
  · exact w.injective.apart read.1 xhi (.inl (by dsimp only; rw [pos]; omega))
  · exact w.injective.apart read.1 xhi (.inr (by dsimp only; rw [pos]; omega))

set_option maxHeartbeats 2000000 in
/-- **B1 block-1 bridge.** From `VocabBack` at block 1 (`0x40420f`), run the
    3 instructions storing the vocabulary pointer and calling `malloc(128000)`,
    delivering `ScoresEntry` at `0x40639d` for `scoresThen`. -/
theorem scoresWalkToEntry {l entry H₀ ds H x v b}
    (cut : CutState l .tokenizer entry H₀) (back : VocabBack l entry H₀ ds H x v)
    (next : ∀ {finish y w}, ScoresEntry l entry H₀ finish H y w (Llama2c.word v 0) →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) finish y.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) ds x.machine
      (b + (3 + armedCount x.machine.external)) := by
  let s₀ := atPrefix l entry
  let slot := cut.extra.1
  have room0 : Build.Allocation.scores.room ⟨v, x.machine.external⟩ :=
    Build.mainScoresRoom back.here back.registers (by decide : 2080 ≤ 32712)
  have src : ScoresSource l entry H₀ x v := ⟨⟨ds, H, back.frame⟩, back.physical.safe, room0⟩
  obtain ⟨w₀, args0, enter0, walk0⟩ := scoresSteps v x.machine.external room0
  have layout0 : Llama2c.ReadCheckpoint.StdioLayout (heapEnv l) 0x418078 (mainCaller s₀).rsp 32712 56 :=
    mainCaller_rsp s₀ ▸ slot.layout
  have si : Llama2c.word (entryCall s₀).args 6 = reg s₀ .rsi := by
    simp only [entryCall, Llama2c.word, argsOf_get]; rfl
  obtain ⟨rdP0, _, _, _, hiP0, _, apP0⟩ := slot.path
  have initial : Build.MainHeap (mainCaller s₀) (siteRegs s₀) s₀.external (heapEnv l) H₀ 0x418078
      (tableRanges s₀) 32712 56 :=
    tableKeepReady (tableModelKeep (slotMainHeap slot) layout0 slot.built.mapping) layout0
      (si ▸ rdP0) (by rw [mainCaller_rsp, si]; exact hiP0) (si ▸ apP0)
  have v4 : Llama2c.word v 4 = reg s₀ .rsp - BitVec.ofNat 64 72 := by
    rw [back.registers.stack, mainCaller_rsp]; dsimp only [s₀]; bv_omega
  have v5 : Llama2c.word v 5 = reg s₀ .rsp + 8 + 368 := by
    rw [back.registers.object, mainCaller_rsp]; dsimp only [s₀]; bv_omega
  apply scoresWalk (entry := entry) src back.exhausted back.state back.agrees back.running back.only (b := b)
  intro now y th spos ag run only pc
  obtain ⟨p, k, w, rfl, outside, state, times, args, stored, rfl, pathK, active, only'⟩ :=
    spos.atEntry src run pc
  -- Relate `scoresTarget w (scoresMem v k)` to `scoresTarget w₀ (scoresMem v x.machine.external)` via `Shifted`
  obtain ⟨u₂, walk₂, sh⟩ := shiftedSteps (t₁ := scoresThread v x.machine.external)
    (t₂ := scoresThread v k) ⟨k, times, rfl⟩ walk0
    (fun hj pre => (scoresInside back.physical.apart pre hj).2.1)
  have sameEnd : scoresTarget w (scoresMem v k) = u₂ := by
    have rest := Musl.Fmt.Scan.stepsPrefix' pathK walk₂ (Nat.le_refl _)
    simp only [Nat.sub_self] at rest
    cases rest; rfl
  have shifted : Shifted (scoresTarget w₀ (scoresMem v x.machine.external)) (scoresTarget w (scoresMem v k)) :=
    sameEnd ▸ sh
  -- Transport `TokFrame`, `HeapAt`, `PhysicalFacts`, `BeforeFopen` from `x.machine` via `times` and `frScores`
  let g : KernelState := {x.machine with external := k}
  obtain ⟨moved, _⟩ := back.frame.timers back.physical.safe times
  obtain ⟨kernelK, _, roomK⟩ := src.retimed times
  have physG : AllocatorReplies.PhysicalFacts l g := PhysicalFacts.timers back.physical times
  have frScores : KeptBytes k y.machine.external [(Llama2c.word v 5, 8), (Build.slot v, 8)] :=
    stored ▸ ((KeptBytes.store k (Llama2c.word v 5) (Llama2c.word v 0)).trans
      (KeptBytes.store _ (Build.slot v) (0x40421b : BitVec 64)))
  have wK : Window k (reg s₀ .rsp + 8 + 968) 32712 56 := moved.heap.window
  have lowK : 32712 ≤ (reg s₀ .rsp + 8 + 968).toNat := wK.low
  have floorK : 0x419000 ≤ (reg s₀ .rsp + 8 + 968).toNat - 32712 := moved.layout.stackBase
  have staticScores {a : BitVec 64} {bits : Nat} (ha : a.toNat + bits / 8 ≤ 0x419000) :
      memLoad y.machine.external a bits = memLoad k a bits := by
    have lim : (0x419000 : Nat) ≤ Memory.userLimit := by decide
    have ha' : a.toNat + bits / 8 ≤ Memory.userLimit := by omega
    apply frScores.load ha'
    intro r hr
    obtain ⟨_, rhi, ⟨rlo, _⟩ | ⟨rlo, _⟩⟩ := scoresRangeGeometry wK v4 v5 hr <;>
      exact wK.injective.apart ha' rhi (.inl (by dsimp only; omega))
  have readY {a : BitVec 64} {n : Nat} (rd : Readable k a n) : Readable y.machine.external a n :=
    frScores.readable rd
  -- Registers at `y.machine`
  have yv (i : Nat) (hi : i < Reg.count) (m : i ∈ ([4, 5, 22, 53] : List Nat)) :=
    mallocVal active i hi m
  have rspY : reg y.machine .rsp = reg s₀ .rsp - BitVec.ofNat 64 80 := by
    have e := (argsOf_get64 _ 4 (by decide)).symm.trans (congrArg (Value.get 64) (yv 4 (by decide) (by decide)))
    exact e.trans (args.2.1.trans (by change Llama2c.word v 4 - 8 = _; rw [v4]; bv_omega))
  have rbpY : reg y.machine .rbp = reg s₀ .rsp + 8 + 368 := by
    have e := (argsOf_get64 _ 5 (by decide)).symm.trans (congrArg (Value.get 64) (yv 5 (by decide) (by decide)))
    exact e.trans ((congrArg (Value.get 64) (args.2.2.get 5 (by decide) (by decide))).trans v5)
  have fsY : Llama2c.word (argsOf (Machine.ThreadContext.capture y.machine)) 53 = 0x418078 := by
    have e : Llama2c.word (argsOf (Machine.ThreadContext.capture y.machine)) 53 = Llama2c.word w 53 :=
      congrArg (Value.get 64) (yv 53 (by decide) (by decide))
    exact e.trans ((congrArg (Value.get 64) (args.2.2.get 53 (by decide) (by decide))).trans back.registers.fs)
  have dfY : (argsOf (Machine.ThreadContext.capture y.machine))[22].get 1 = 0 := by
    rw [yv 22 (by decide) (by decide), args.2.2.get 22 (by decide) (by decide)]
    exact back.registers.df
  have own := moved.built.owns 9 (by decide)
  have initH : H.ctx.initDone ≠ 0 := by
    rcases own with zero | ⟨_, owned⟩
    · exact (moved.built.classifier zero).elim
    · exact initOfAlloc moved.heap.inv owned
  have bank : BytesKept k y.machine.external (frameKeep s₀) :=
    frameKeepScores slot wK v4 v5 frScores
  obtain ⟨bFr, eqFr⟩ := frScores.eq
  have reY : Reentry y.machine := mallocReentry ag run (ripOfPc ag run pc)
  have frame80 : TokFrame l entry H₀ (ds ++ p) H y.machine 80 :=
    ({ rsp := rspY
       rbp := rbpY
       saved := fun save member =>
         frameWordKeptScores wK v4 v5 frScores (by revert save member; decide) (BitVec.isLt _) slot.top
           (moved.saved save member)
       ret := by
         have := frameWordKeptScores (d := 0) (val := 0x401220) wK v4 v5 frScores (by decide) (by decide) slot.top
           (by simpa using moved.ret)
         simpa using this
       fs := fsY
       df := dfY
       heap := moved.heap.keptSafe initH frScores (fun r hr =>
         moved.heap.windowSafe (scoresRangeGeometry wK v4 v5 hr).1)
       layout := moved.layout
       kept := fun r hr i hi => (bank r hr i hi).trans (moved.kept r hr i hi)
       built := moved.built.stored bank frScores
       fresh := moved.fresh
       row := moved.row
       walk := moved.walk
       kernel := kernelOnMain moved.kernel (by rw [eqFr]) frScores.nextPage
       reentry := reY
       shutdown := ⟨⟨readY moved.shutdown.fini.1, (staticScores (by decide)).trans moved.shutdown.fini.2⟩,
         ⟨readY moved.shutdown.weak.1, (staticScores (by decide)).trans moved.shutdown.weak.2⟩,
         ⟨readY moved.shutdown.lock.1, (staticScores (by decide)).trans moved.shutdown.lock.2⟩,
         readY moved.shutdown.tid, readY moved.shutdown.flag⟩
       tid := (staticScores (by decide)).trans moved.tid
       auxv := fun z => absurd z initH
       beforeChat := moved.beforeChat.ofFields (by unfold Musl.Stdio.field; exact staticScores (by decide))
         (by unfold Musl.Stdio.field; exact staticScores (by decide))
         (by unfold Musl.Stdio.field; exact staticScores (by decide)) } : TokFrame l entry H₀ ds H y.machine 80).travel (outsideGap outside)
  have closedStart := back.frame.outside cut.closed
  have gap := OrdinaryTravel.noReturn outside.noEntry closedStart.noCrossing
  have heapY : HeapAt l (ds ++ p) H := heapOnMain back.heap gap (by rw [state]; exact frame80.heap.inv)
  have censusY : FrontBound l (ds ++ p) 1 := Llama2c.MapWeights.PageAllowance.travel back.receipts gap
  have files : Files k y.machine.external :=
    filesKept ⟨physG.apart, rfl, fun _ _ _ _ => rfl⟩ frScores (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact roomK.1
      · exact roomK.2)
  have storeG : y.machine.external = {g.external with backing := y.machine.external.backing} := by
    rw [eqFr]
  have spaceG : Memory.space y.machine.external = Memory.space g.external := by rw [storeG]; rfl
  have pagesG : y.machine.external.backing.nextPage = g.external.backing.nextPage := frScores.nextPage
  have physY : AllocatorReplies.PhysicalFacts l y.machine :=
    physG.backing storeG ⟨files.2.1, files.2.2⟩
      ⟨fun q hq => pagesG ▸ physG.space.allocated.files q (files.2.1 ▸ hq),
       fun a q off found => pagesG ▸ physG.space.allocated.mapped a q off (spaceG ▸ found)⟩
      files.1
  -- BeforeFopen across `times` and `frScores`
  have bfK := back.files.timers times
  have streamsY : Concrete.StdioInv l y.machine H :=
    streamsOnMain bfK.streams bfK.streams.noFiles storeG (fun a bits ha => staticScores ha)
  have pipesY : y.machine.external.pipes = k.pipes := by
    have h := congrArg KernelData.pipes eqFr; exact h
  have pristineY : Pristine l y.machine :=
    bfK.pristine.ofFields
      (by simp only [Llama2c.pipeBytes, KernelData.pipe?, pipesY])
      (by simp only [Llama2c.pipeBytes, KernelData.pipe?, pipesY])
      (by unfold Musl.Stdio.field; rw [staticScores (by decide), staticScores (by decide)]; exact bfK.pristine.empty)
      (fun f hf off ho => by
        unfold Musl.Stdio.field
        apply staticScores
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ho
        rcases hf with rfl | rfl <;> rcases ho with rfl | rfl <;> decide)
  have pathY : ParsedPath H y.machine.external (reg s₀ .rsp + 8) (reg s₀ .rsi) 116 := by
    obtain ⟨rdP, b0, b1, b2, loP, hiP, offP⟩ := bfK.path
    have rdP' : Readable k (reg s₀ .rsi) 8 := rdP
    have loP' : (reg s₀ .rsp + 8 + 968).toNat ≤ (reg s₀ .rsi).toNat := loP
    have byteAt (off : Nat) (hoff : off < 8) :
        memLoad y.machine.external (reg s₀ .rsi + BitVec.ofNat 64 off) 8 =
          memLoad k (reg s₀ .rsi + BitVec.ofNat 64 off) 8 := by
      have pos := toNat_add_ofNat rdP'.1 hoff
      apply frScores.load (by rw [pos]; have := rdP'.1; omega)
      intro r hr
      obtain ⟨_, rhi, ⟨rlo, rsz⟩ | ⟨rlo, rsz⟩⟩ := scoresRangeGeometry wK v4 v5 hr <;>
        exact wK.injective.apart (by rw [pos]; have := rdP'.1; omega) rhi
          (.inr (by dsimp only; rw [pos]; omega))
    have b0' : memLoad y.machine.external (reg s₀ .rsi) 8 = 47 := by
      have h := byteAt 0 (by decide)
      rw [BitVec.add_zero] at h
      exact h.trans b0
    exact ⟨readY rdP, b0', (byteAt 1 (by decide)).trans b1, (byteAt 2 (by decide)).trans b2,
      loP, hiP, offP⟩
  have openRoomY : Nonempty (Musl.Stdio.OpenEntry.KernelRoom y.machine.external (reg s₀ .rsi) true) := by
    obtain ⟨roomOpen⟩ := bfK.openRoom
    have roomOpen' : Musl.Stdio.OpenEntry.KernelRoom k (reg s₀ .rsi) true := roomOpen
    have loP : (reg s₀ .rsp + 8 + 968).toNat ≤ (reg s₀ .rsi).toNat := bfK.path.2.2.2.2.1
    have rdP : Readable k (reg s₀ .rsi) 8 := bfK.path.1
    exact Llama2c.ReadCheckpoint.kernelRoomKept roomOpen' frScores (fun r hr => by
      obtain ⟨_, rhi, ⟨rlo, rsz⟩ | ⟨rlo, rsz⟩⟩ := scoresRangeGeometry wK v4 v5 hr <;>
        exact wK.injective.apart rdP.1 rhi (.inr (by dsimp only; omega)))
  have zeroY : (Memory.space y.machine.external).mappingAt? 0 = none := by
    rw [frScores.space]; exact bfK.zero
  have filesY : BeforeFopen l entry H y.machine :=
    ⟨streamsY, pristineY, pathY, openRoomY, tokenizerUnmapped physY, zeroY⟩
  have reachedY : FrontReached l entry H₀ (ds ++ p) H y 1 80 :=
    ⟨outside.exhausted, state, ag, only', physY, heapY, frame80, back.account, censusY⟩
  have kept := Build.mainAllocationsStack moved.layout moved.heap.inv wK frScores
    (fun _ hr => (scoresRangeGeometry wK v4 v5 hr).1)
  have memory : FrontMemory s₀ H₀ y.machine.external := by
    refine ⟨?_, readY (readableTimers back.memory.gs.1 times),
      (staticScores (by decide)).trans ((Musl.memLoad_of_memory times.memory.1 times.memory.2.1 _ _).trans back.memory.gs.2)⟩
    intro r hr i hi
    exact (kept r (back.retained _ hr) i hi).trans
      ((congrArg (fun m : KernelData => memByte m _) (timers_rest times)).trans (back.memory.bytes r hr i hi))
  exact next (ScoresEntry.ofSpan back initial args0 enter0 reachedY filesY memory ⟨_, run, shifted⟩)

end ProvableZdr.Llama2c.BuildTokenizer.Machine
