import ProvableZdr.Llama2c.BuildTokenizer.Machine.GuardSpan
import ProvableZdr.Llama2c.BuildTokenizer.BuildEdges

/-! The null-pointer guard block after `fopen` (block 7: `test rax, rax; je`),
from the RET's successor (`0x404402`) to block 8 (`0x40440b`, `HeaderEntry`)
when non-NULL, or to block 24 (the failed-open diagnostic) when NULL, as a
2-instruction timer-aware span. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Img
open Composition.CallLegs.LocalExpiry

set_option maxRecDepth 16000

/-- Block 7 on a given store. -/
noncomputable abbrev openGuardThread (v : Regs) (m : KernelData) : Thread KernelData :=
  Build.block 7 Fn.build_tokenizer.b7 v m entryStack

/-- The block chosen by the `fopen` return pointer. -/
noncomputable def openGuardNextThread (v w : Regs) (m : KernelData) : Thread KernelData :=
  if Llama2c.word v 0 ≠ 0 then Build.block 8 Fn.build_tokenizer.b8 w m entryStack
  else Build.block 24 Fn.build_tokenizer.b24 w m entryStack

/-- The failed-open diagnostic block's address (block 24). -/
noncomputable abbrev failedOpenPc : BitVec 64 :=
  place_build_tokenizer.pc (Fn.build_tokenizer.fn).code ((Fn.build_tokenizer.fn).code.firsts.get 24 + 0)

/-- Target address of block 7. -/
noncomputable def openGuardTarget (v : Regs) : BitVec 64 :=
  if Llama2c.word v 0 ≠ 0 then place_build_tokenizer.pc (Fn.build_tokenizer.fn).code
      ((Fn.build_tokenizer.fn).code.firsts.get 8 + 0)
  else failedOpenPc

theorem openGuardNextPc (v w : Regs) (m : KernelData) :
    Thread.pc image (openGuardNextThread v w m) = some (openGuardTarget v) := by
  unfold openGuardNextThread openGuardTarget
  split <;> exact builderPc rfl

private theorem openGuardLength :
    ((Fn.build_tokenizer.ir place_build_tokenizer).counts 7).length = 2 := by
  decide +kernel

/-- Block 7 only sets flags, so it keeps all file pages. -/
theorem openGuardBody : BodyKeeps (Fn.build_tokenizer.b7 place_build_tokenizer) := by
  simp only [Fn.build_tokenizer.b7, BodyKeeps, and_true]
  repeat' constructor
  all_goals intro args m val k ev start h
  all_goals first
    | (change some (_, m) = some (val, k) at ev; cases ev; exact h)
    | (rw [exec_rip_kernel (by intro t; first | rfl | (simp only [testR64R64Effect_components]; rfl))] at ev; cases ev; exact h)

/-- Block 7 reaches block 8 (non-NULL) or block 24 (NULL) in two instructions. -/
theorem openGuardProgram (v : Regs) (m : KernelData) :
    ∃ w, StepsN image 2 (openGuardThread v m) (openGuardNextThread v w m) ∧ RegistersKeptBut [19] v w := by
  by_cases nz : Llama2c.word v 0 ≠ 0
  · obtain ⟨w, step, kept⟩ := Build.opened v m entryStack nz
    have path := StepsN.of_blockStep (F := Fn.build_tokenizer.ir place_build_tokenizer) Build.lookup step
    have len : max 1 (((Fn.build_tokenizer.ir place_build_tokenizer).counts (openGuardThread v m).label).length -
        (openGuardThread v m).index) = 2 := by
      change max 1 (((Fn.build_tokenizer.ir place_build_tokenizer).counts 7).length - 0) = 2
      rw [openGuardLength]; rfl
    refine ⟨w, ?_, kept⟩
    unfold openGuardNextThread; rw [ite_eq_left nz]
    exact len ▸ path
  · have zero : Llama2c.word v 0 = 0 := Classical.not_not.mp nz
    obtain ⟨w, step, kept⟩ := Build.openFailed v m entryStack zero
    have path := StepsN.of_blockStep (F := Fn.build_tokenizer.ir place_build_tokenizer) Build.lookup step
    have len : max 1 (((Fn.build_tokenizer.ir place_build_tokenizer).counts (openGuardThread v m).label).length -
        (openGuardThread v m).index) = 2 := by
      change max 1 (((Fn.build_tokenizer.ir place_build_tokenizer).counts 7).length - 0) = 2
      rw [openGuardLength]; rfl
    refine ⟨w, ?_, kept⟩
    unfold openGuardNextThread; rw [ite_eq_right nz]
    exact len ▸ path

/-- Strictly inside block 7. -/
theorem openGuardInside {v m t j} (path : StepsN image j (openGuardThread v m) t) (lt : j < 2)
    (apart : Basic.Space.FilesApart m) :
    t.fn = "build_tokenizer" ∧ ExpiryLocal code t.cursor.body ∧ Thread.pc image t ≠ some (openGuardTarget v) ∧
      Files m t.cursor.store := by
  have inside : (openGuardThread v m).index + j < ((Fn.build_tokenizer.ir place_build_tokenizer).counts (openGuardThread v m).label).length := by
    change 0 + j < ((Fn.build_tokenizer.ir place_build_tokenizer).counts 7).length
    rw [openGuardLength]; omega
  obtain ⟨fn, label, index, loc⟩ := localInsideBlock path Build.lookup inside (Locality.b7 _ _)
  have files := insideBlock path Build.lookup inside openGuardBody ⟨apart, rfl, fun _ _ _ _ => rfl⟩
  refine ⟨fn, loc, ?_, files.2⟩
  rw [builderPc fn, label, index, show (openGuardThread v m).label = 7 from rfl,
    show (openGuardThread v m).index = 0 from rfl]
  unfold openGuardTarget failedOpenPc
  have : j = 0 ∨ j = 1 := by omega
  rcases this with rfl | rfl <;> split <;> decide +kernel

/-- A reached state of block 7. -/
def OpenGuardPos (l : Launch) (start : List Decision) (x : State image) (v : Regs)
    (now : List Decision) (y : State image) : Prop :=
  (∃ p, now = start ++ p ∧ OutsidePrefix l start p) ∧ atPrefix l now = y.machine ∧
  ∃ k t j, TimersExpired x.machine.external k ∧ StepsN image j (openGuardThread v k) t ∧ j ≤ 2 ∧
    AtThread l.tid y t ∧ OnlyTask y.machine l.tid

private theorem storedOpenGuard {v k t j} {y : State image} {tid} (path : StepsN image j (openGuardThread v k) t)
    (active : AtThread tid y t) : y.machine.external = {k with backing := y.machine.external.backing} := by
  rw [←active.relation.store]
  exact stepsN_store path

theorem OpenGuardPos.inside {l start x v now y u} (_src : GuardSource l x)
    (h : OpenGuardPos l start x v now y) (run : Running y l.tid u) (away : Thread.pc image u ≠ some (openGuardTarget v)) :
    ∃ k t j, TimersExpired x.machine.external k ∧ StepsN image j (openGuardThread v k) t ∧ j < 2 ∧
      AtThread l.tid y t ∧ OnlyTask y.machine l.tid ∧ u = t := by
  obtain ⟨_, _, k, t, j, times, path, le, active, only⟩ := h
  have same := runningUnique run active.running
  subst same
  refine ⟨k, u, j, times, path, ?_, active, only, rfl⟩
  rcases Nat.lt_or_ge j 2 with lt | ge
  · exact lt
  · obtain rfl : j = 2 := by omega
    obtain ⟨w, walk, _⟩ := openGuardProgram v k
    have rest := Musl.Fmt.Scan.stepsPrefix' path walk (Nat.le_refl _)
    simp only [Nat.sub_self] at rest
    cases rest
    exact (away (openGuardNextPc v w k)).elim

theorem OpenGuardPos.physical {l x v k t j} {y : State image} (src : GuardSource l x)
    (times : TimersExpired x.machine.external k) (path : StepsN image j (openGuardThread v k) t) (lt : j < 2)
    (active : AtThread l.tid y t) :
    t.fn = "build_tokenizer" ∧ Spec.Llama2c.Safe l.initial y.machine l.tid l.ports ∧
      (∀ id, y.machine.external.socket? id = none) ∧ NoExternalZombie y.machine.external := by
  have kernel := kernelRetimed src.kernel src.phys times
  have phys := PhysicalFacts.timers src.phys times
  have mem := storedOpenGuard path active
  obtain ⟨fn, _, _, files⟩ := openGuardInside path lt kernel.filesApart
  refine ⟨fn, safeBacking phys.safe mem (by rw [←active.relation.store]; exact files.2.2), fun id => ?_, ?_⟩
  · rw [mem]; exact kernel.socketAbsent id
  · obtain ⟨_, _, staged, _, _⟩ := kernel.staged
    exact staged.zombies.of_processes (by rw [mem])

theorem OpenGuardPos.notBack {l start x v now y} (src : GuardSource l x)
    (h : OpenGuardPos l start x v now y) (s₀ : KernelState) (done_ : RowStop l .tokenizer s₀ y.machine) : False := by
  have rip : (Machine.ThreadContext.capture y.machine).RIP = 0x401220 := done_.1.1.1.rip
  obtain ⟨_, state, k, t, j, times, path, le, active, only⟩ := h
  rcases Nat.lt_or_ge j 2 with lt | ge
  · have fn := (openGuardInside path lt (kernelRetimed src.kernel src.phys times).filesApart).1
    exact builderNotAtBack active state.symm fn (state ▸ rip)
  · obtain rfl : j = 2 := by omega
    obtain ⟨w, walk, _⟩ := openGuardProgram v k
    have rest := Musl.Fmt.Scan.stepsPrefix' path walk (Nat.le_refl _)
    simp only [Nat.sub_self] at rest
    cases rest
    have fn : (openGuardNextThread v w k).fn = "build_tokenizer" := by unfold openGuardNextThread; split <;> rfl
    exact builderNotAtBack active state.symm fn (state ▸ rip)

theorem openGuardNext {v m t j} (path : StepsN image j (openGuardThread v m) t) (lt : j < 2) :
    ∃ t', t.step image = .next t' := by
  obtain ⟨w, walk, _⟩ := openGuardProgram v m
  exact firstInstruction (Musl.Fmt.Scan.stepsPrefix' path walk (by omega)) (by omega)

/-- Block 7's span, handing over at block 8 (non-NULL) or block 24 (NULL). -/
noncomputable def openGuardSpan {l entry x} (v : Regs) (src : GuardSource l x) (start : List Decision) :
    Span l instrs .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) (openGuardTarget v) where
  holds := OpenGuardPos l start x v
  physical h := h.2.1
  safe h run away := by
    obtain ⟨k, t, j, times, path, lt, active, _, rfl⟩ := h.inside src run away
    exact (OpenGuardPos.physical src times path lt active).2.1
  network h run away id event := by
    obtain ⟨k, t, j, times, path, lt, active, _, rfl⟩ := h.inside src run away
    exact engine_network_absent id event ((OpenGuardPos.physical src times path lt active).2.2.1 id)
  zombies h run away := by
    obtain ⟨k, t, j, times, path, lt, active, _, rfl⟩ := h.inside src run away
    exact (OpenGuardPos.physical src times path lt active).2.2.2
  sites h _ run away := by
    obtain ⟨k, t, j, times, path, lt, active, _, rfl⟩ := h.inside src run away
    exact builderSiteFacts active h.2.1.symm (OpenGuardPos.physical src times path lt active).1
  boundary h done_ := (h.notBack src _ done_).elim
  keepRun := by
    intro now y z i u h _ run away go
    obtain ⟨k, t, j, times, path, lt, active, only, rfl⟩ := h.inside src run away
    obtain ⟨⟨p, rfl, outside⟩, state, _⟩ := h
    have fn := (OpenGuardPos.physical src times path lt active).1
    obtain ⟨t', step⟩ := openGuardNext path lt
    obtain ⟨after_, alone⟩ := active.afterRun only step go
    have away' := builderRequestNone active state.symm fn
    obtain ⟨outside', state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    exact ⟨⟨p ++ [.run i], by rw [List.append_assoc], outside'⟩, by rw [List.append_assoc]; exact state',
      k, t', j + 1, times, path.trans (.succ step (.zero _)), by omega, after_, alone⟩
  keepSchedule := by
    intro now y d u h _ run away go
    obtain ⟨k, t, j, times, path, lt, active, only, rfl⟩ := h.inside src run away
    obtain ⟨⟨p, rfl, outside⟩, state, _⟩ := h
    have fn := (OpenGuardPos.physical src times path lt active).1
    have away' := builderRequestNone active state.symm fn
    obtain ⟨outside', state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    exact ⟨⟨p ++ [.schedule d], by rw [List.append_assoc], outside'⟩, by rw [List.append_assoc]; exact state',
      k, u, j, times, path, by omega, active, only⟩
  keepTrigger := by
    intro now y z fl a u h _ run away go
    obtain ⟨k, t, j, times, path, lt, active, only, rfl⟩ := h.inside src run away
    obtain ⟨⟨p, rfl, outside⟩, state, _⟩ := h
    have apart := (kernelRetimed src.kernel src.phys times).filesApart
    have fn := (OpenGuardPos.physical src times path lt active).1
    have away' := builderRequestNone active state.symm fn
    obtain ⟨outside', state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    rcases active.agrees.trigger_every fl a with no | ⟨opened, st, dl, tm, found, kind, armed, go', _⟩
    · rw [go] at no; cases no
    rw [go'] at go
    cases go
    have same : y.machine.external.openFiles = k.openFiles := by rw [storedOpenGuard path active]
    have path' := expiredPath path (fun pre short => (openGuardInside pre (by omega) apart).2.1) fl st dl tm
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
    exact builderDecoded active (OpenGuardPos.physical src times path lt active).1

/-- From `fopen`'s RET successor at block 7, run block 7 to block 8 or block 24. -/
theorem openGuardWalk {l entry start x v} (src : GuardSource l x)
    (ex : (Ladder.trace P l.initial start).ending = .exhausted) (state : atPrefix l start = x.machine)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (openGuardThread v x.machine.external))
    (only : OnlyTask x.machine l.tid) {b : Nat}
    (next : ∀ {now y th}, OpenGuardPos l start x v now y → Agrees instrs.lifting y → Running y l.tid th →
      OnlyTask y.machine l.tid → Thread.pc image th = some (openGuardTarget v) →
      IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) now y.machine b) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) start x.machine
      (b + (2 + armedCount x.machine.external)) := by
  have apart := src.kernel.filesApart
  obtain ⟨w, walk, _⟩ := openGuardProgram v x.machine.external
  have held : OpenGuardPos l start x v start x :=
    ⟨⟨[], by simp, OutsidePrefix.start ex⟩, state, x.machine.external, _, 0, .refl _, .zero _, by omega, ⟨ag, run⟩, only⟩
  have walk' := Walk.ofSteps walk (fun pre short => (openGuardInside pre short apart).2.1)
  exact (openGuardSpan (entry := entry) v src start).indexedThen next _ ⟨_, _, held, ag, run, only, walk', openGuardNextPc v w _⟩ (Nat.le_refl _)

theorem OpenGuardPos.atTarget {l start x v now y th} (src : GuardSource l x)
    (h : OpenGuardPos l start x v now y) (run : Running y l.tid th) (pc : Thread.pc image th = some (openGuardTarget v)) :
    ∃ p k w, now = start ++ p ∧ OutsidePrefix l start p ∧ atPrefix l now = y.machine ∧
      TimersExpired x.machine.external k ∧ RegistersKeptBut [19] v w ∧ y.machine.external = k ∧
      th = openGuardNextThread v w k ∧ AtThread l.tid y th ∧ OnlyTask y.machine l.tid := by
  obtain ⟨⟨p, rfl, outside⟩, state, k, t, j, times, path, le, active, only⟩ := h
  have same := runningUnique run active.running
  subst same
  rcases Nat.lt_or_ge j 2 with lt | ge
  · exact ((openGuardInside path lt (kernelRetimed src.kernel src.phys times).filesApart).2.2.1 pc).elim
  obtain rfl : j = 2 := by omega
  obtain ⟨w, walk, kept⟩ := openGuardProgram v k
  have rest := Musl.Fmt.Scan.stepsPrefix' path walk (Nat.le_refl _)
  simp only [Nat.sub_self] at rest
  cases rest
  have store : y.machine.external = k := by
    rw [←active.relation.store]; unfold openGuardNextThread; split <;> rfl
  exact ⟨p, k, w, rfl, outside, state, times, kept, store, rfl, active, only⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine
