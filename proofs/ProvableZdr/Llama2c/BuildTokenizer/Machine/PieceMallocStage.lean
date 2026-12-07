import ProvableZdr.Llama2c.BuildTokenizer.Machine.LoopExtra
import ProvableZdr.Llama2c.BuildTokenizer.Machine.ScoresSpan
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableFrame
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableMapping
import ProvableZdr.Llama2c.BuildTokenizer.BuildRecord
import ProvableZdr.Llama2c.BuildTokenizer.BuildMainPieceMalloc
import ProvableZdr.Llama2c.BuildTokenizer.FileCursorHeap
import ProvableZdr.Llama2c.Basic.PageZero
import ProvableZdr.Llama2c.Launch.HeapImage
import ProvableZdr.Llama2c.Musl.Stdio.FileRepWords

/-! Stage 3 of the tokenizer record loop (`pieceMalloc`):
- Block 16 (`Build.pieceMalloc`, 6 instructions) as a timer-aware span
  (`pieceMallocWalk`) handing off at the public `malloc` wrapper (`0x40639d`,
  return word `0x404499`);
- Public `malloc(bytesAt i + 1)` via `paidTableMalloc .piece`, keeping BOTH the
  `NULL` and non-`NULL` outcomes, using `pieceKeep` (`(rsp - 80, 1112)`,
  `(modelBase, mappingLength)`, `frameKeep`) plus `dataByteAfterHeap` for
  static stdio objects, `GS`, and `.rodata`;
- Full reconstruction of `MallocPhase` at block 17 (`0x404499`), including
  `TokFrame`, `FileStateAt`, `Records`, `Object`, `RecordRegs`, `r14`, `r15`,
  `LoopExtra` fields, `PieceAccount l J' (i + 1)`, and `AmortizedReceipts l finish (i + 1)`
  when `piecePtr ≠ 0`. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Llama2c.Main.Cleanup
open Mallocng ScratchDepth.Interior Musl.Stdio Img Llama2c.Calls Llama2c.MapWeights
open Prelude.Execution.CallingConvention (mxcsrControlBits)
open Composition.CallLegs.LocalExpiry

set_option maxRecDepth 16000

/-! ### Phase data structures for Stage 3 (`LengthPhase → MallocPhase`) -/

/-- State at block 16 (`0x404480`) after successful score and length reads for record `i`. -/
structure LengthPhase (l : Launch) (entry : List Decision) (H₀ : HeapState)
    (ds : List Decision) (J : HeapState) (x : State image)
    (tables : Llama2c.BuildTokenizer.Tables) (fp : Ptr) (i : Nat) (v : Regs) : Prop where
  inside : i < 32000
  exhausted : (Ladder.trace P l.initial ds).ending = .exhausted
  state : atPrefix l ds = x.machine
  agrees : Agrees instrs.lifting x
  running : Running x l.tid (Build.block 16 Fn.build_tokenizer.b16 v x.machine.external entryStack)
  only : OnlyTask x.machine l.tid
  regs : Build.RecordRegs (mainCaller (atPrefix l entry)) i fp 0x418078 v
  frame : TokFrame l entry H₀ ds J x.machine 72
  heap : HeapAt l ds J
  account : PieceAccount l J i
  file : FileStateAt l J x.machine fp (Build.filePos i + 8)
  extra : LoopExtra l entry H₀ ds J x.machine fp i
  tableAlloc : (tables.vocab = 0 ∨ (tables.vocab, 256000) ∈ J.allocs) ∧
    (tables.scores, 128000) ∈ J.allocs
  records : i = 0 ∨ Llama2c.BuildTokenizer.Records tables J x.machine.external i
  separate : ∀ j < 26,
    let p := transformerField x.machine.external (reg (atPrefix l entry) .rsp + 8 + 80) j
    p ≠ 0 → p ≠ tables.vocab ∧ p ≠ tables.scores ∧ ∀ k < i, p ≠ tables.ptr x.machine.external k
  objectWords : Build.Object x.machine.external (reg (atPrefix l entry) .rsp + 8 + 368) tables
  score : memLoad x.machine.external (tables.score i) 32 = Build.scoreAt i
  length : Build.recordLen v x.machine.external = BitVec.ofNat 32 (Build.bytesAt i)
  pipe : PipeDevice l

/-- State at block 17 (`0x404499`) immediately after `malloc(bytesAt i + 1)` returns. -/
structure MallocPhase (l : Launch) (entry : List Decision) (H₀ : HeapState)
    (ds : List Decision) (J : HeapState) (y : State image)
    (tables : Llama2c.BuildTokenizer.Tables) (fp : Ptr) (i : Nat) (u : Regs) : Prop where
  inside : i < 32000
  exhausted : (Ladder.trace P l.initial ds).ending = .exhausted
  state : atPrefix l ds = y.machine
  agrees : Agrees instrs.lifting y
  running : Running y l.tid (Build.block 17 Fn.build_tokenizer.b17 u y.machine.external entryStack)
  only : OnlyTask y.machine l.tid
  regs : Build.RecordRegs (mainCaller (atPrefix l entry)) i fp 0x418078 u
  r14 : Llama2c.word u 14 = Build.recordSlot u y.machine.external
  r15 : Llama2c.word u 15 = BitVec.ofNat 64 (Build.bytesAt i)
  frame : TokFrame l entry H₀ ds J y.machine 72
  heap : HeapAt l ds J
  file : FileStateAt l J y.machine fp (Build.filePos i + 8)
  physical : AllocatorReplies.PhysicalFacts l y.machine
  zero : (Memory.space y.machine.external).mappingAt? 0 = none
  fpNotEntry : ∀ n, (fp, n) ∉ H₀.allocs
  vocabNotEntry : let p := memLoad y.machine.external (reg (atPrefix l entry) .rsp + 8 + 368) 64
    p ≠ 0 → ∀ n, (p, n) ∉ H₀.allocs
  scoresNotEntry : let p := memLoad y.machine.external (reg (atPrefix l entry) .rsp + 8 + 368 + 8) 64
    p ≠ 0 → ∀ n, (p, n) ∉ H₀.allocs
  stdioImage : StdioImageFacts l y.machine
  mxcsr : mxcsrControlBits ((argsOf (Machine.ThreadContext.capture y.machine))[39].get 32) =
    mxcsrControlBits ((argsOf (Machine.ThreadContext.capture (atPrefix l entry)))[39].get 32)
  entryAllocs : ∀ r ∈ H₀.allocs, r ∈ J.allocs
  entryBytes : BytesKept (atPrefix l entry).external y.machine.external H₀.allocs
  gs : Readable y.machine.external 0x417324 4 ∧ memLoad y.machine.external 0x417324 32 = 64
  outcome :
    Llama2c.word u 0 = 0 ∨
    (Llama2c.word u 0 ≠ 0 ∧ (Llama2c.word u 0, Build.bytesAt i + 1) ∈ J.allocs ∧
      (∀ n, (Llama2c.word u 0, n) ∉ H₀.allocs) ∧
      Llama2c.word u 0 ≠ fp ∧ Llama2c.word u 0 ≠ tables.vocab ∧ Llama2c.word u 0 ≠ tables.scores ∧
      (∀ k < i, Llama2c.word u 0 ≠ tables.ptr y.machine.external k) ∧
      (∀ j < 26, transformerField y.machine.external (reg (atPrefix l entry) .rsp + 8 + 80) j ≠ Llama2c.word u 0) ∧
      PieceAccount l J (i + 1) ∧ AmortizedReceipts l ds (i + 1))
  tableAlloc : (tables.vocab = 0 ∨ (tables.vocab, 256000) ∈ J.allocs) ∧
    (tables.scores, 128000) ∈ J.allocs
  records : i = 0 ∨ Llama2c.BuildTokenizer.Records tables J y.machine.external i
  separate : ∀ j < 26,
    let p := transformerField y.machine.external (reg (atPrefix l entry) .rsp + 8 + 80) j
    p ≠ 0 → p ≠ tables.vocab ∧ p ≠ tables.scores ∧ ∀ k < i, p ≠ tables.ptr y.machine.external k
  objectWords : Build.Object y.machine.external (reg (atPrefix l entry) .rsp + 8 + 368) tables
  score : memLoad y.machine.external (tables.score i) 32 = Build.scoreAt i
  length : Build.recordLen u y.machine.external = BitVec.ofNat 32 (Build.bytesAt i)
  pipe : PipeDevice l

/-! ### Block 16 timer-aware span (`pieceMallocWalk`) -/

noncomputable abbrev pieceMallocThread (v : Regs) (m : KernelData) : Thread KernelData :=
  Build.block 16 Fn.build_tokenizer.b16 v m entryStack

noncomputable abbrev pieceMallocTarget (w : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"malloc", 0, 0, ⟨w, Fn.malloc.b0 place_malloc, m⟩, Build.frames 17 0x404499 entryStack⟩

noncomputable abbrev pieceMallocMem (v : Regs) (m : KernelData) : KernelData :=
  Build.pushed v m 0x404499

private theorem b16Len : ((Fn.build_tokenizer.ir place_build_tokenizer).counts 16).length = 6 := by
  decide +kernel

private theorem b16Body : BodyKeeps (Fn.build_tokenizer.b16 place_build_tokenizer) := by
  simp only [Fn.build_tokenizer.b16, BodyKeeps, and_true]
  repeat' constructor
  all_goals intro args m val k ev start h
  all_goals first
    | (change some (_, m) = some (val, k) at ev; cases ev; exact h)
    | (rw [exec_rip_kernel (by intro t; first | rfl |
        (simp only [leaR32Effect_components, leaR64Effect_components, movsxdR64R32Effect_components]; rfl))] at ev
       cases ev; exact h)
    | (rw [exec_load_kernel (by intro t; first | rfl |
        (simp only [movR32M32Effect_components, movR64M64Effect_components]; rfl))] at ev
       split at ev <;> cases ev; exact h)
    | (rw [exec_push_kernel] at ev; split at ev <;> cases ev; exact h.store (by assumption))

private theorem pieceMallocSteps (v : Regs) (m : KernelData) (room : Build.Allocation.piece.room ⟨v, m⟩) :
    ∃ w, Build.Allocation.piece.args ⟨v, m⟩ w ∧
      Thread.enterFn image "malloc" w (pieceMallocMem v m) (Build.frames 17 0x404499 entryStack) =
        some (pieceMallocTarget w (pieceMallocMem v m)) ∧
      StepsN image 6 (pieceMallocThread v m) (pieceMallocTarget w (pieceMallocMem v m)) := by
  obtain ⟨w, call, size, r14, r15, sp, kept⟩ := Build.pieceMalloc v m entryStack room.1 room.2.1 room.2.2
  have fn : image.func "malloc" = some (Fn.malloc.ir place_malloc) := rfl
  have entered : Thread.enterFn image "malloc" w (pieceMallocMem v m) (Build.frames 17 0x404499 entryStack) =
      some (pieceMallocTarget w (pieceMallocMem v m)) := by
    rw [Thread.enterFn_of_func fn, Thread.enter_of_func fn]; rfl
  rw [entered] at call
  have path := StepsN.of_blockStep (F := Fn.build_tokenizer.ir place_build_tokenizer) Build.lookup call
  have len : max 1 (((Fn.build_tokenizer.ir place_build_tokenizer).counts 16).length - 0) = 6 := by
    rw [b16Len]; decide
  exact ⟨w, ⟨size, r14, r15, sp, kept⟩, entered, len ▸ path⟩

private theorem pieceMallocEnd {v m t} (room : Build.Allocation.piece.room ⟨v, m⟩)
    (path : StepsN image 6 (pieceMallocThread v m) t) :
    ∃ w, Build.Allocation.piece.args ⟨v, m⟩ w ∧ t = pieceMallocTarget w (pieceMallocMem v m) ∧
      Thread.enterFn image "malloc" w (pieceMallocMem v m) (Build.frames 17 0x404499 entryStack) = some t := by
  obtain ⟨w, args, entered, walk⟩ := pieceMallocSteps v m room
  have rest := Musl.Fmt.Scan.stepsPrefix' path walk (Nat.le_refl _)
  simp only [Nat.sub_self] at rest
  cases rest
  exact ⟨w, args, rfl, entered⟩

private theorem pieceMallocNext {v m t j} (room : Build.Allocation.piece.room ⟨v, m⟩)
    (path : StepsN image j (pieceMallocThread v m) t) (lt : j < 6) : ∃ t', t.step image = .next t' := by
  obtain ⟨w, _, _, walk⟩ := pieceMallocSteps v m room
  exact firstInstruction (Musl.Fmt.Scan.stepsPrefix' path walk (by omega)) (by omega)

private theorem mallocAvoided16 : avoidsAddr (0x40639d : BitVec 64) = true := by
  decide +kernel

private theorem pieceMallocInside {v m t j} (apart : Basic.Space.FilesApart m)
    (path : StepsN image j (pieceMallocThread v m) t) (lt : j < 6) :
    t.fn = "build_tokenizer" ∧ ExpiryLocal code t.cursor.body ∧ Thread.pc image t ≠ some 0x40639d ∧
      Files m t.cursor.store := by
  have inside : (pieceMallocThread v m).index + j <
      ((Fn.build_tokenizer.ir place_build_tokenizer).counts (pieceMallocThread v m).label).length := by
    change 0 + j < ((Fn.build_tokenizer.ir place_build_tokenizer).counts 16).length
    rw [b16Len]; omega
  obtain ⟨fn, _, _, loc⟩ := localInsideBlock path Build.lookup inside (Locality.b16 _ _)
  have fs := insideBlock path Build.lookup inside b16Body ⟨apart, rfl, fun _ _ _ _ => rfl⟩
  exact ⟨fn, loc, builderPcNe fn mallocAvoided16, fs.2⟩

private structure PieceMallocSource (l : Launch) (entry : List Decision) (H₀ : HeapState)
    (x : State image) (v : Regs) : Prop where
  frame : ∃ ds J, TokFrame l entry H₀ ds J x.machine 72
  safe : Llama2c.Safe l.initial x.machine l.tid l.ports
  room : Build.Allocation.piece.room ⟨v, x.machine.external⟩

private theorem PieceMallocSource.retimed {l entry H₀ x v k} (src : PieceMallocSource l entry H₀ x v)
    (times : TimersExpired x.machine.external k) :
    KernelFacts l {x.machine with external := k} ∧
      Llama2c.Safe l.initial {x.machine with external := k} l.tid l.ports ∧
      Build.Allocation.piece.room ⟨v, k⟩ := by
  obtain ⟨ds, J, frame⟩ := src.frame
  have moved := frame.timers src.safe times
  exact ⟨moved.1.kernel, moved.2, readableTimers src.room.1 times, readableTimers src.room.2.1 times,
    writableTimers src.room.2.2 times⟩

private def PieceMallocPos (l : Launch) (start : List Decision) (x : State image) (v : Regs)
    (now : List Decision) (y : State image) : Prop :=
  (∃ p, now = start ++ p ∧ OutsidePrefix l start p) ∧ atPrefix l now = y.machine ∧
  ∃ k t j, TimersExpired x.machine.external k ∧ StepsN image j (pieceMallocThread v k) t ∧ j ≤ 6 ∧
    AtThread l.tid y t ∧ OnlyTask y.machine l.tid

private theorem storedPieceMalloc {v k t j} {y : State image} {tid}
    (path : StepsN image j (pieceMallocThread v k) t) (active : AtThread tid y t) :
    y.machine.external = {k with backing := y.machine.external.backing} := by
  rw [← active.relation.store]
  exact stepsN_store path

private theorem PieceMallocPos.inside {l entry H₀ start x v now y u}
    (src : PieceMallocSource l entry H₀ x v) (h : PieceMallocPos l start x v now y)
    (run : Running y l.tid u) (away : Thread.pc image u ≠ some 0x40639d) :
    ∃ k t j, TimersExpired x.machine.external k ∧ StepsN image j (pieceMallocThread v k) t ∧ j < 6 ∧
      AtThread l.tid y t ∧ OnlyTask y.machine l.tid ∧ u = t := by
  obtain ⟨_, _, k, t, j, times, path, le, active, only⟩ := h
  have same := runningUnique run active.running
  subst same
  refine ⟨k, u, j, times, path, ?_, active, only, rfl⟩
  rcases Nat.lt_or_ge j 6 with lt | ge
  · exact lt
  · obtain rfl : j = 6 := by omega
    obtain ⟨_, _, room⟩ := src.retimed times
    obtain ⟨w, _, rfl, _⟩ := pieceMallocEnd room path
    exact (away rfl).elim

private theorem PieceMallocPos.physical {l entry H₀ x v k t j} {y : State image}
    (src : PieceMallocSource l entry H₀ x v) (times : TimersExpired x.machine.external k)
    (path : StepsN image j (pieceMallocThread v k) t) (lt : j < 6) (active : AtThread l.tid y t) :
    t.fn = "build_tokenizer" ∧ Spec.Llama2c.Safe l.initial y.machine l.tid l.ports ∧
      (∀ id, y.machine.external.socket? id = none) ∧ NoExternalZombie y.machine.external := by
  obtain ⟨kernel, safe, _⟩ := src.retimed times
  have mem := storedPieceMalloc path active
  obtain ⟨fn, _, _, files⟩ := pieceMallocInside kernel.filesApart path lt
  refine ⟨fn, safeBacking safe mem (by rw [← active.relation.store]; exact files.2.2), fun id => ?_, ?_⟩
  · rw [mem]; exact kernel.socketAbsent id
  · obtain ⟨_, _, staged, _, _⟩ := kernel.staged
    exact staged.zombies.of_processes (by rw [mem])

private theorem PieceMallocPos.notBack {l entry H₀ start x v now y}
    (src : PieceMallocSource l entry H₀ x v) (h : PieceMallocPos l start x v now y)
    (s₀ : KernelState) (done_ : RowStop l .tokenizer s₀ y.machine) : False := by
  have rip : (Machine.ThreadContext.capture y.machine).RIP = 0x401220 := done_.1.1.1.rip
  obtain ⟨_, state, k, t, j, times, path, le, active, _⟩ := h
  rcases Nat.lt_or_ge j 6 with lt | ge
  · obtain ⟨kernel, _, _⟩ := src.retimed times
    have fn := (pieceMallocInside kernel.filesApart path lt).1
    exact builderNotAtBack active state.symm fn (state ▸ rip)
  · obtain rfl : j = 6 := by omega
    obtain ⟨_, _, room⟩ := src.retimed times
    obtain ⟨w, _, rfl, _⟩ := pieceMallocEnd room path
    have at_ := ripOfPc active.agrees active.running
      (show Thread.pc image (pieceMallocTarget w (pieceMallocMem v k)) = some 0x40639d from rfl)
    rw [at_] at rip
    exact absurd rip (by decide)

private noncomputable def pieceMallocSpan {l entry H₀ x v}
    (src : PieceMallocSource l entry H₀ x v) (start : List Decision) :
    Span l instrs .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) 0x40639d where
  holds := PieceMallocPos l start x v
  physical h := h.2.1
  safe h run away := by
    obtain ⟨k, t, j, times, path, lt, active, _, rfl⟩ := h.inside src run away
    exact (PieceMallocPos.physical src times path lt active).2.1
  network h run away id event := by
    obtain ⟨k, t, j, times, path, lt, active, _, rfl⟩ := h.inside src run away
    exact engine_network_absent id event ((PieceMallocPos.physical src times path lt active).2.2.1 id)
  zombies h run away := by
    obtain ⟨k, t, j, times, path, lt, active, _, rfl⟩ := h.inside src run away
    exact (PieceMallocPos.physical src times path lt active).2.2.2
  sites h _ run away := by
    obtain ⟨k, t, j, times, path, lt, active, _, rfl⟩ := h.inside src run away
    exact builderSiteFacts active h.2.1.symm (PieceMallocPos.physical src times path lt active).1
  boundary h done_ := (h.notBack src _ done_).elim
  keepRun := by
    intro now y z i u h _ run away go
    obtain ⟨k, t, j, times, path, lt, active, only, rfl⟩ := h.inside src run away
    obtain ⟨⟨p, rfl, outside⟩, state, _⟩ := h
    obtain ⟨_, _, room⟩ := src.retimed times
    have fn := (PieceMallocPos.physical src times path lt active).1
    obtain ⟨t', step⟩ := pieceMallocNext room path lt
    obtain ⟨after_, alone⟩ := active.afterRun only step go
    have away' := builderRequestNone active state.symm fn
    obtain ⟨outside', state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    exact ⟨⟨p ++ [.run i], by rw [List.append_assoc], outside'⟩, by rw [List.append_assoc]; exact state',
      k, t', j + 1, times, path.trans (.succ step (.zero _)), by omega, after_, alone⟩
  keepSchedule := by
    intro now y d u h _ run away go
    obtain ⟨k, t, j, times, path, lt, active, only, rfl⟩ := h.inside src run away
    obtain ⟨⟨p, rfl, outside⟩, state, _⟩ := h
    have fn := (PieceMallocPos.physical src times path lt active).1
    have away' := builderRequestNone active state.symm fn
    obtain ⟨outside', state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    exact ⟨⟨p ++ [.schedule d], by rw [List.append_assoc], outside'⟩, by rw [List.append_assoc]; exact state',
      k, u, j, times, path, by omega, active, only⟩
  keepTrigger := by
    intro now y z fl a u h _ run away go
    obtain ⟨k, t, j, times, path, lt, active, only, rfl⟩ := h.inside src run away
    obtain ⟨⟨p, rfl, outside⟩, state, _⟩ := h
    obtain ⟨kernel, _, _⟩ := src.retimed times
    have fn := (PieceMallocPos.physical src times path lt active).1
    have away' := builderRequestNone active state.symm fn
    obtain ⟨outside', state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    rcases active.agrees.trigger_every fl a with no | ⟨opened, st, dl, tm, found, kind, armed, go', _⟩
    · rw [go] at no; cases no
    rw [go'] at go
    cases go
    have same : y.machine.external.openFiles = k.openFiles := by rw [storedPieceMalloc path active]
    have path' := expiredPath path (fun pre short => (pieceMallocInside kernel.filesApart pre (by omega)).2.1) fl st dl tm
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
    exact builderDecoded active (PieceMallocPos.physical src times path lt active).1

private theorem pieceMallocWalk {l entry H₀ start x v} (src : PieceMallocSource l entry H₀ x v)
    (ex : (Ladder.trace P l.initial start).ending = .exhausted) (state : atPrefix l start = x.machine)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (pieceMallocThread v x.machine.external))
    (only : OnlyTask x.machine l.tid) {b : Nat}
    (next : ∀ {now y th}, PieceMallocPos l start x v now y → Agrees instrs.lifting y → Running y l.tid th →
      OnlyTask y.machine l.tid → Thread.pc image th = some 0x40639d →
      TokCont l entry now y.machine b) :
    TokCont l entry start x.machine (b + (6 + armedCount x.machine.external)) := by
  have apart := (src.retimed (.refl _)).1.filesApart
  obtain ⟨w, _, _, walk⟩ := pieceMallocSteps v x.machine.external src.room
  have held : PieceMallocPos l start x v start x :=
    ⟨⟨[], by simp, OutsidePrefix.start ex⟩, state, x.machine.external, _, 0, .refl _, .zero _, by omega, ⟨ag, run⟩, only⟩
  have walk' := Walk.ofSteps walk (fun pre short => (pieceMallocInside apart pre short).2.1)
  exact (pieceMallocSpan src start).indexedThen next _ ⟨_, _, held, ag, run, only, walk', rfl⟩ (Nat.le_refl _)

private theorem PieceMallocPos.atEntry {l entry H₀ start x v now y th}
    (src : PieceMallocSource l entry H₀ x v) (h : PieceMallocPos l start x v now y)
    (run : Running y l.tid th) (pc : Thread.pc image th = some 0x40639d) :
    ∃ p k w, now = start ++ p ∧ OutsidePrefix l start p ∧ atPrefix l now = y.machine ∧
      TimersExpired x.machine.external k ∧ Build.Allocation.piece.args ⟨v, k⟩ w ∧
      y.machine.external = pieceMallocMem v k ∧
      th = pieceMallocTarget w (pieceMallocMem v k) ∧
      Thread.enterFn image "malloc" w (pieceMallocMem v k) (Build.frames 17 0x404499 entryStack) = some th ∧
      AtThread l.tid y th ∧ OnlyTask y.machine l.tid := by
  obtain ⟨⟨p, rfl, outside⟩, state, k, t, j, times, path, le, active, only⟩ := h
  have same := runningUnique run active.running
  subst same
  obtain ⟨kernel, _, room⟩ := src.retimed times
  rcases Nat.lt_or_ge j 6 with lt | ge
  · exact ((pieceMallocInside kernel.filesApart path lt).2.2.1 pc).elim
  obtain rfl : j = 6 := by omega
  obtain ⟨w, args, rfl, entered⟩ := pieceMallocEnd room path
  exact ⟨p, k, w, rfl, outside, state, times, args, active.relation.store.symm, rfl, entered, active, only⟩

/-! ### Minimal keep list for piece `malloc` and data-segment / stdio preservation -/

/-- Protected caller ranges during a piece `malloc`:
    - `(reg s₀ .rsp - 80, 1112)` = builder saves, return PC, `recordLen` (`rsp + 12`),
      tokenizer object (`base + 368`), and main's frame `(base, 976)`;
    - `(modelBase, mappingLength)` = mapped model checkpoint;
    - `frameKeep s₀` = main's frame ranges, mode strings, and sentinels.
    Static stdio globals, `GS`, `.rodata`, and `gotFdopen` survive unconditionally via
    `dataByteAfterHeap` without appearing in `pieceKeep`. -/
noncomputable def pieceKeep (s₀ : KernelState) : List Range :=
  let base := reg s₀ .rsp + 8
  (reg s₀ .rsp - 80, 1112) :: (modelBase s₀.external base, mappingLength) :: frameKeep s₀

/-- Every byte in the data segment `(0x416fa0, 0x1220)` outside `ctxAddr (0x417400, 64)`
    and `errnoAddr 0x418078 (0x4180ac, 4)` is unchanged by any `HeapPost` whose
    Mallocng.scratch lies at or above `0x419000`. -/
theorem dataByteAfterHeap {l : Launch} {c : Call} {H J : HeapState} {keep o depth request}
    (old : HeapInv (heapEnv l) c.mem H)
    (post : HeapPost ⟨c, heapEnv l, H, 0x418078, keep⟩ o J depth request)
    (scratchFloor : 0x419000 ≤ (scratchBase ⟨c, heapEnv l, H, 0x418078, keep⟩ depth).toNat)
    {p : Ptr} (lo : 0x416fa0 ≤ p.toNat) (hi : p.toNat + 1 ≤ 0x4181c0)
    (offCtx : p.toNat < 0x417400 ∨ 0x4177a0 ≤ p.toNat)
    (offErrno : p.toNat < 0x4180ac ∨ 0x4180b0 ≤ p.toNat) :
    memByte o.store p = memByte c.mem p := by
  let hc : HeapCall := ⟨c, heapEnv l, H, 0x418078, keep⟩
  have f : FileHeap.Foreign hc.E p 1 :=
    ⟨(0x416fa0, 0x1220), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))), lo, hi⟩
  apply post.frame.bytes
  · exact Nat.lt_of_lt_of_le hi (by decide)
  · simpa only [Nat.add_zero] using FileHeap.offHeap (c := hc) old post f 0 (by decide)
  · intro w member
    simp only [ownWrites, scratch, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · change ¬ ((0x417400 : Ptr).toNat ≤ p.toNat ∧ p.toNat < (0x417400 : Ptr).toNat + 0x3a0)
      rw [show (0x417400 : Ptr).toNat = 0x417400 by decide]; omega
    · change ¬ ((0x418078 + 0x34 : Ptr).toNat ≤ p.toNat ∧ p.toNat < (0x418078 + 0x34 : Ptr).toNat + 4)
      rw [show (0x418078 + 0x34 : Ptr).toNat = 0x4180ac by decide]; omega
    · change ¬ ((scratchBase hc depth).toNat ≤ p.toNat ∧ p.toNat < (scratchBase hc depth).toNat + depth)
      have hsf : 0x419000 ≤ (scratchBase hc depth).toNat := scratchFloor
      omega

theorem dataLoadAfterHeap {l : Launch} {c : Call} {H J : HeapState} {keep o depth request}
    (old : HeapInv (heapEnv l) c.mem H)
    (post : HeapPost ⟨c, heapEnv l, H, 0x418078, keep⟩ o J depth request)
    (scratchFloor : 0x419000 ≤ (scratchBase ⟨c, heapEnv l, H, 0x418078, keep⟩ depth).toNat)
    {p : Ptr} {bits : Nat} (lo : 0x416fa0 ≤ p.toNat) (hi : p.toNat + bits / 8 ≤ 0x4181c0)
    (offCtx : p.toNat + bits / 8 ≤ 0x417400 ∨ 0x4177a0 ≤ p.toNat)
    (offErrno : p.toNat + bits / 8 ≤ 0x4180ac ∨ 0x4180b0 ≤ p.toNat) :
    memLoad o.store p bits = memLoad c.mem p bits := by
  apply memLoad_congr
  intro i hi'
  have addr := LinuxUserProofs.toNat_add_ofNat (a := p) (n := bits / 8) (Nat.le_trans hi (by decide)) hi'
  exact dataByteAfterHeap old post scratchFloor (by rw [addr]; omega) (by rw [addr]; omega)
    (by rw [addr]; omega) (by rw [addr]; omega)

theorem dataForeignAt {l : Launch} {p : Ptr} {n : Nat}
    (lo : 0x416fa0 ≤ p.toNat) (hi : p.toNat + n ≤ 0x4181c0) :
    FileHeap.Foreign (heapEnv l) p n :=
  ⟨(0x416fa0, 0x1220), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))), lo, hi⟩

/-- `PipeStdioInv` for `[⟨fp, .tokenizer⟩]` survives any piece `malloc` whose
    Mallocng.scratch sits at or above `0x419000`. -/
theorem stdioInv_afterHeap {l : Launch} {c : Call} {H J : HeapState} {keep o fp R below above}
    {s z : KernelState}
    (layout : Llama2c.ReadCheckpoint.StdioLayout (heapEnv l) 0x418078 R below above)
    (old : HeapInv (heapEnv l) c.mem H)
    (post : HeapPost ⟨c, heapEnv l, H, 0x418078, keep⟩ o J)
    (inj : AllInjective o.store)
    (payload : BytesKept c.mem o.store H.allocs)
    (live : ∀ a ∈ H.allocs, a ∈ J.allocs)
    (inMem : c.mem = s.external) (outMem : o.store = z.external)
    (scratchFloor : 0x419000 ≤ (scratchBase ⟨c, heapEnv l, H, 0x418078, keep⟩).toNat)
    (pipes : PipeFrame l z)
    (stdio : PipeStdioInv l (FileHeap.owns H) [⟨fp, .tokenizer⟩] s) :
    PipeStdioInv l (FileHeap.owns J) [⟨fp, .tokenizer⟩] z := by
  let hc : HeapCall := ⟨c, heapEnv l, H, 0x418078, keep⟩
  have writeF {p n} (f : FileHeap.Foreign hc.E p n) (wr : Writable Img.code c.mem p n) :
      Writable Img.code o.store p n := layout.codeEq ▸
    FileHeap.foreignWritable (c := hc) old post f (layout.codeEq ▸ wr) layout.instructions
  have readF {p n} (f : FileHeap.Foreign hc.E p n) (rd : Readable c.mem p n) :
      Readable o.store p n := FileHeap.foreignReadable (c := hc) old post f rd
  have staticRep {p : Ptr} {kind : Musl.Stdio.FileKind} (lo : 0x416fa0 ≤ p.toNat) (hi : p.toNat + Musl.Stdio.fileBytes ≤ 0x417400)
      (blo : 0x4177a0 ≤ (kind.buffer p).toNat) (bhi : (kind.buffer p).toNat + kind.capacity ≤ 0x4180ac)
      (rep : FileRep c.mem p kind) : FileRep o.store p kind := by
    have f := dataForeignAt (l := l) lo (Nat.le_trans hi (by decide))
    have bf := dataForeignAt (l := l) (Nat.le_trans (by decide) blo) (Nat.le_trans bhi (by decide))
    refine rep.words (readF f rep.readable) (writeF f rep.writable)
      (readF bf rep.bufRead) (writeF bf rep.bufWrite) ?_
    intro off bits mem
    have posB : 0 < bits / 8 := (repWordsFit _ mem).1
    have fit : off + bits / 8 ≤ Musl.Stdio.fileBytes := (repWordsFit _ mem).2
    have pos := LinuxUserProofs.toNat_add_ofNat (a := p) (n := Musl.Stdio.fileBytes)
      (Nat.le_trans hi (by decide)) (i := off) (by change off < Musl.Stdio.fileBytes; omega)
    unfold Musl.Stdio.field
    exact dataLoadAfterHeap old post scratchFloor (by rw [pos]; omega) (by rw [pos]; omega)
      (.inl (by rw [pos]; omega)) (.inl (by rw [pos]; omega))
  have sIn : FileRep z.external stdin .stdin :=
    outMem ▸ staticRep (by decide) (by decide) (by decide) (by decide) (inMem.symm ▸ stdio.staticIn)
  have sOut : FileRep z.external stdout .stdout :=
    outMem ▸ staticRep (by decide) (by decide) (by decide) (by decide) (inMem.symm ▸ stdio.staticOut)
  have sErr : FileRep z.external stderr .stderr :=
    outMem ▸ staticRep (by decide) (by decide) (by decide) (by decide) (inMem.symm ▸ stdio.staticErr)
  have loadLow {p : Ptr} {bits : Nat} (lo : 0x416fa0 ≤ p.toNat) (hi : p.toNat + bits / 8 ≤ 0x417400) :
      memLoad z.external p bits = memLoad s.external p bits := by
    rw [← outMem, ← inMem]
    exact dataLoadAfterHeap old post scratchFloor lo (Nat.le_trans hi (by decide)) (.inl hi)
      (.inl (Nat.le_trans hi (by decide)))
  have loadMid {p : Ptr} {bits : Nat} (lo : 0x4177a0 ≤ p.toNat) (hi : p.toNat + bits / 8 ≤ 0x4180ac) :
      memLoad z.external p bits = memLoad s.external p bits := by
    rw [← outMem, ← inMem]
    exact dataLoadAfterHeap old post scratchFloor (Nat.le_trans (by decide) lo)
      (Nat.le_trans hi (by decide)) (.inr lo) (.inl hi)
  have own0 : (fp, allocationBytes) ∈ H.allocs := (stdio.heapFiles ⟨fp, .tokenizer⟩ List.mem_cons_self).2.1
  have own1 : (fp, allocationBytes) ∈ J.allocs := live _ own0
  have rep0 : FileRep c.mem fp .tokenizer := inMem.symm ▸ (stdio.heapFiles ⟨fp, .tokenizer⟩ List.mem_cons_self).2.2.1
  have fd0 : DescriptorIs c.mem 4 (.file l.ports.tokenizer) :=
    inMem.symm ▸ (stdio.heapFiles ⟨fp, .tokenizer⟩ List.mem_cons_self).2.2.2
  have rep1 : FileRep z.external fp .tokenizer := by
    obtain ⟨rd, wr⟩ := FileHeap.allocationAccess post.inv own1
    rw [layout.codeEq] at wr
    have pos : (fp + 240).toNat = fp.toNat + 240 :=
      LinuxUserProofs.toNat_add_ofNat rd.1 (i := 240) (show 240 < allocationBytes by decide)
    have sz : fp.toNat + Musl.Stdio.fileBytes ≤ fp.toNat + allocationBytes := Nat.add_le_add_left (by decide) _
    have last : (fp + 240).toNat + 1024 ≤ fp.toNat + allocationBytes := by rw [pos]; change _ ≤ _ + 1264; omega
    rw [← outMem]
    refine rep0.words (rd.sub (Nat.le_refl _) sz) (wr.sub (Nat.le_refl _) sz)
      (rd.sub (by change fp.toNat ≤ (fp + 240).toNat; rw [pos]; omega) last)
      (wr.sub (by change fp.toNat ≤ (fp + 240).toNat; rw [pos]; omega) last) ?_
    intro off bits mem
    exact FileHeap.fieldKept payload own0 (Nat.le_trans (repWordsFit _ mem).2 (by decide))
  have fd1 : DescriptorIs z.external 4 (.file l.ports.tokenizer) :=
    outMem ▸ FileHeap.descriptors post.frame 4 (.inl ⟨l.ports.tokenizer, rfl⟩) fd0
  have pipesEq : z.external.pipes = s.external.pipes := by rw [← outMem, post.frame.pipes, inMem]
  have pipeBytesEq (id : PipeId) : Llama2c.pipeBytes z id = Llama2c.pipeBytes s id := by
    simp only [Llama2c.pipeBytes, KernelData.pipe?, pipesEq]
  refine ⟨sIn, sOut, sErr, ?_, pipes, ?_, ?_, ?_, ?_, ?_, ?_,
    stdio.distinct, stdio.kinds, stdio.two, ?_, ?_, ?_, ?_, ?_⟩
  · intro pair hp
    obtain ⟨rd, eq⟩ := stdio.references pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨outMem ▸ readF (dataForeignAt (l := l) (by decide) (by decide)) (inMem.symm ▸ rd),
        (loadLow (by decide) (by decide)).trans eq⟩
  · unfold Musl.Stdio.field
    exact (loadLow (by decide) (by decide)).trans stdio.stderrLbf
  · exact ⟨outMem ▸ readF (dataForeignAt (l := l) (by decide) (by decide)) (inMem.symm ▸ stdio.noThreads.1),
      (loadLow (by decide) (by decide)).trans stdio.noThreads.2⟩
  · exact ⟨outMem ▸ readF (dataForeignAt (l := l) (by decide) (by decide)) (inMem.symm ▸ stdio.needLocks.1),
      (loadLow (by decide) (by decide)).trans stdio.needLocks.2⟩
  · exact ⟨outMem ▸ readF (dataForeignAt (l := l) (by decide) (by decide)) (inMem.symm ▸ stdio.listLock.1),
      (loadMid (by decide) (by decide)).trans stdio.listLock.2⟩
  · exact ⟨outMem ▸ readF (dataForeignAt (l := l) (by decide) (by decide)) (inMem.symm ▸ stdio.listHead.1),
      outMem ▸ writeF (dataForeignAt (l := l) (by decide) (by decide)) (inMem.symm ▸ stdio.listHead.2)⟩
  · obtain ⟨hd, prev, next⟩ := stdio.links
    refine ⟨(loadMid (by decide) (by decide)).trans hd, ?_, ?_⟩
    · rw [← outMem]; exact (FileHeap.fieldKept payload own0 (by decide)).trans (inMem ▸ prev)
    · change field z.external fp 112 64 = 0
      rw [← outMem]; exact (FileHeap.fieldKept payload own0 (by decide)).trans (inMem ▸ next)
  · intro f hf
    obtain rfl := List.mem_singleton.mp hf
    exact ⟨.inr rfl, own1, rep1, fd1⟩
  · intro f hf g hg ne
    obtain rfl := List.mem_singleton.mp hf
    obtain rfl := List.mem_singleton.mp hg
    exact (ne rfl).elim
  · intro f hf r hr
    obtain rfl := List.mem_singleton.mp hf
    rw [← outMem]
    have rIn : 0x416fa0 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x4181c0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have rdFp := (FileHeap.allocationAccess post.inv own1).1
    exact inj.apart rdFp.1 (Nat.le_trans rIn.2 (by decide))
      (Llama2c.Calls.alloc_foreign post.inv own1 (dataForeignAt (l := l) rIn.1 rIn.2))
  · obtain ⟨n, buffered, bytes, eq⟩ := stdio.input
    have f8 : field z.external stdin 8 64 = field s.external stdin 8 64 := loadLow (by decide) (by decide)
    have f16 : field z.external stdin 16 64 = field s.external stdin 16 64 := loadLow (by decide) (by decide)
    refine ⟨n, buffered, ⟨by rw [f8, f16]; exact bytes.extent, ?_, ?_⟩, by rw [pipeBytesEq]; exact eq⟩
    · intro ne
      rw [f8]
      have rb := stdio.staticIn.readBounds
      rcases rb with ⟨p0, l0⟩ | ⟨loB, _, hiB⟩
      · have ex := bytes.extent; rw [p0, l0] at ex
        have : buffered.length = 0 := by omega
        exact (ne (List.eq_nil_of_length_eq_zero this)).elim
      · have ex := bytes.extent
        have loBuf : 0x4177e8 ≤ (field s.external stdin 8 64).toNat := loB
        have hiBuf : (field s.external stdin 8 64).toNat + buffered.length ≤ 0x417be8 := by
          have hhi : (field s.external stdin 16 64).toNat ≤ 0x417be8 := hiB
          omega
        exact outMem ▸ readF (dataForeignAt (l := l) (by omega) (by omega)) (inMem.symm ▸ bytes.readable ne)
    · intro idx hidx
      rw [f8]
      have rb := stdio.staticIn.readBounds
      rcases rb with ⟨p0, l0⟩ | ⟨loB, _, hiB⟩
      · have ex := bytes.extent; rw [p0, l0] at ex; omega
      · have ex := bytes.extent
        have loBuf : 0x4177e8 ≤ (field s.external stdin 8 64).toNat := loB
        have hiBuf : (field s.external stdin 8 64).toNat + buffered.length ≤ 0x417be8 := by
          have hhi : (field s.external stdin 16 64).toNat ≤ 0x417be8 := hiB
          omega
        have pos := LinuxUserProofs.toNat_add_ofNat (a := field s.external stdin 8 64) (n := buffered.length)
          (by unfold Memory.userLimit; omega) hidx
        exact (loadMid (by rw [pos]; omega) (by rw [pos]; omega)).trans (bytes.bytes idx hidx)
  · change (Llama2c.pipeBytes z l.ports.sink).length +
      ((field z.external stdout 40 64).toNat - (field z.external stdout 56 64).toNat) +
      ((field z.external stderr 40 64).toNat - (field z.external stderr 56 64).toNat) ≤ _
    rw [pipeBytesEq,
      show field z.external stdout 40 64 = field s.external stdout 40 64 from loadLow (by decide) (by decide),
      show field z.external stdout 56 64 = field s.external stdout 56 64 from loadLow (by decide) (by decide),
      show field z.external stderr 40 64 = field s.external stderr 40 64 from loadLow (by decide) (by decide),
      show field z.external stderr 56 64 = field s.external stderr 56 64 from loadLow (by decide) (by decide)]
    exact stdio.budget

/-! ### Extending `TokFrame.heap` to `pieceKeep` and checking `mallocSpec.pre` -/

private theorem modelBaseKept {l entry H₀ ds J s depth}
    (frame : TokFrame l entry H₀ ds J s depth) :
    modelBase s.external (reg (atPrefix l entry) .rsp + 8) =
      modelBase (atPrefix l entry).external (reg (atPrefix l entry) .rsp + 8) := by
  let base := reg (atPrefix l entry) .rsp + 8
  have bank : (base, 368) ∈ frameKeep (atPrefix l entry) := List.mem_cons_self
  change memLoad s.external (base + 80 + 272) 64 = memLoad (atPrefix l entry).external (base + 80 + 272) 64
  rw [show base + 80 + 272 = base + BitVec.ofNat 64 352 by bv_omega]
  exact FileHeap.fieldKept frame.kept bank (by decide : 352 + 64 / 8 ≤ 368)

private theorem pieceKeepHeap {l entry H₀ ds J s depth}
    (frame : TokFrame l entry H₀ ds J s depth) :
    HeapHere (heapEnv l) J 0x418078 (pieceKeep (atPrefix l entry)) s.external
      (reg (atPrefix l entry) .rsp + 8 + 968) 32712 56 := by
  let s₀ := atPrefix l entry
  let base := reg s₀ .rsp + 8
  let root := base + 968
  have mbEq : modelBase s₀.external base = modelBase s.external base := (modelBaseKept frame).symm
  have model := frame.built.mapping
  have offModel {r : Range} (foreign : FileHeap.Foreign (heapEnv l) r.1 r.2) :
      NumDisjoint (modelBase s.external base, mappingLength) r := by
    obtain ⟨area, mem, lo, hi⟩ := foreign
    exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ ⟨lo, hi⟩ (model.2.2.1 area mem)
  have ctx : FileHeap.Foreign (heapEnv l) ctxAddr ctxSize :=
    ⟨_, frame.layout.dataSeg, by decide, by decide⟩
  have errno : FileHeap.Foreign (heapEnv l) (errnoAddr 0x418078) 4 :=
    ⟨_, frame.layout.dataSeg, by decide, by decide⟩
  have withModel : HeapHere (heapEnv l) J 0x418078
      ((modelBase s₀.external base, mappingLength) :: frameKeep s₀) s.external root 32712 56 := by
    refine { frame.heap with keepOff := ?_, keepMapped := ?_ }
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | old
      · rw [mbEq]
        exact ⟨model.2.2.2.1, offModel (r := (ctxAddr, ctxSize)) ctx,
          offModel (r := (errnoAddr 0x418078, 4)) errno⟩
      · exact frame.heap.keepOff r old
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | old
      · rw [mbEq]; exact model.2.2.2.2
      · exact frame.heap.keepMapped r old
  have stackEq : reg s₀ .rsp - 80 = root - BitVec.ofNat 64 1056 := by
    dsimp [root, base]; bv_omega
  have withWin := keepWindow withModel (k := 1056) (n := 1112) (by decide) (by decide) (by decide)
    frame.layout.errnoOut
  rw [← stackEq] at withWin
  exact withWin

private theorem pieceKeepDisjointScratch {l entry H₀ ds J s depth}
    (slot : TokenizerSlot l H₀ (atPrefix l entry))
    (frame : TokFrame l entry H₀ ds J s depth) :
    let root := reg (atPrefix l entry) .rsp + 8 + 968
    ∀ x ∈ pieceKeep (atPrefix l entry), NumDisjoint x (root - 2080, stackScratch) := by
  intro root x hx
  have w := frame.heap.window
  have low : 32712 ≤ root.toNat := w.low
  have floor : 0x419000 ≤ root.toNat - 32712 := frame.layout.stackBase
  have atLo : (root - 2080).toNat = root.toNat - 2080 := w.at_ (k := 2080) (by decide)
  have scratchF : FileHeap.Foreign (heapEnv l) (root - 2080) stackScratch :=
    w.foreignAt frame.layout.stackForeign (k := 2080) (by decide) (by decide)
  unfold pieceKeep at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · have atG : (reg (atPrefix l entry) .rsp - 80).toNat = root.toNat - 1056 := by
      rw [show reg (atPrefix l entry) .rsp - 80 = root - BitVec.ofNat 64 1056 by dsimp [root]; bv_omega]
      exact w.at_ (k := 1056) (by decide)
    right; unfold stackScratch; dsimp only; rw [atLo, atG]; omega
  · rcases List.mem_cons.mp hx with rfl | hx
    · rw [← modelBaseKept frame]
      obtain ⟨area, mem, lo, hi⟩ := scratchF
      exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ ⟨lo, hi⟩ (frame.built.mapping.2.2.1 area mem)
    · simp only [frameKeep, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have b : (root - BitVec.ofNat 64 968).toNat = root.toNat - 968 := w.at_ (k := 968) (by decide)
        rw [show root - BitVec.ofNat 64 968 = reg (atPrefix l entry) .rsp + 8 by dsimp [root]; bv_omega] at b
        right; unfold stackScratch; dsimp only; rw [atLo, b]; omega
      · have b : (root - BitVec.ofNat 64 56).toNat = root.toNat - 56 := w.at_ (k := 56) (by decide)
        rw [show root - BitVec.ofNat 64 56 = reg (atPrefix l entry) .rsp + 8 + 912 by dsimp [root]; bv_omega] at b
        right; unfold stackScratch; dsimp only; rw [atLo, b]; omega
      · have high : root.toNat ≤ (memLoad (atPrefix l entry).external (reg (atPrefix l entry) .rsp + 8 + 8) 64).toNat :=
          slot.argvHigh
        right; unfold stackScratch; dsimp only; rw [atLo]; omega
      · left; unfold stackScratch; dsimp only; rw [atLo]
        exact Nat.le_trans (by decide : (ProvableZdr.Llama2c.Main.Mode.Test.generate.literal).toNat + 9 ≤ 0x419000) (by omega)
      · left; unfold stackScratch; dsimp only; rw [atLo]
        exact Nat.le_trans (by decide : (ProvableZdr.Llama2c.Main.Mode.Test.chat.literal).toNat + 5 ≤ 0x419000) (by omega)
      · have b : (root - BitVec.ofNat 64 2697).toNat = root.toNat - 2697 := w.at_ (k := 2697) (by decide)
        rw [show root - BitVec.ofNat 64 2697 = reg (atPrefix l entry) .rsp + 8 - 1729 by dsimp [root]; bv_omega] at b
        left; unfold stackScratch; dsimp only; rw [atLo, b]; omega
      · have b : (root - BitVec.ofNat 64 2185).toNat = root.toNat - 2185 := w.at_ (k := 2185) (by decide)
        rw [show root - BitVec.ofNat 64 2185 = reg (atPrefix l entry) .rsp + 8 - 1217 by dsimp [root]; bv_omega] at b
        left; unfold stackScratch; dsimp only; rw [atLo, b]; omega

/-! ### Stage 3 theorem (`pieceMallocStage`) -/

private theorem liveB16 : ∀ i ∈ ([4, 5, 22, 39, 53] : List Nat),
    (i, i) ∈ entryMap (Fn.build_tokenizer.live 16) := by decide +kernel

private theorem liveB17 : ∀ i ∈ ([0, 3, 4, 5, 12, 13, 14, 15, 22, 39, 53] : List Nat),
    (i, i) ∈ entryMap (Fn.build_tokenizer.live 17) := by decide +kernel

private theorem liveMalloc : ∀ i ∈ ([4, 5, 22, 39, 53] : List Nat),
    (i, i) ∈ entryMap (Fn.malloc.live 0) := by decide +kernel

private theorem needSmallLe (n : Nat) (h : n ≤ 28) : needPages n ≤ 24 := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨
      n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨
      n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem pieceMallocPushFile {l entry H₀ ds J fp i} {sK : KernelState} {y : State image}
    (slot : TokenizerSlot l H₀ (atPrefix l entry))
    (moved : TokFrame l entry H₀ ds J sK 72)
    (fileK : FileStateAt l J sK fp (Build.filePos i + 8))
    (frPush : KeptBytes sK.external y.machine.external [(reg (atPrefix l entry) .rsp - 80, 8)])
    (pipesEqK : y.machine.external.pipes = sK.external.pipes)
    (ftEqK : y.machine.external.fileTables = sK.external.fileTables)
    (ofEqK : y.machine.external.openFiles = sK.external.openFiles)
    (curEqK : y.machine.external.current = sK.external.current)
    (tasksEqK : y.machine.external.tasks = sK.external.tasks)
    (procsEqK : y.machine.external.processes = sK.external.processes)
    (physY : AllocatorReplies.PhysicalFacts l y.machine) :
    BytesKept sK.external y.machine.external J.allocs ∧
      FileStateAt l J y.machine fp (Build.filePos i + 8) := by
  let s₀ := atPrefix l entry
  let S := reg s₀ .rsp
  let base := S + 8
  let root := base + 968
  have pushAlloc : BytesKept sK.external y.machine.external J.allocs := by
    intro r hr idx hidx
    have rd := (FileHeap.allocationAccess moved.heap.inv hr).1
    have hlim := rd.1
    have pos := LinuxUserProofs.toNat_add_ofNat hlim hidx
    apply frPush.bytes _ (by rw [pos]; omega)
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    have inW : InWindow root 32712 56 (S - 80, 8) :=
      ⟨1056, by decide, by change 8 ≤ 1056 + 56; decide, by dsimp [root, base]; bv_omega⟩
    have off := (HeapHere.offWindow moved.heap.stackOff moved.heap.window inW).regions
    have rReg := FileHeap.allocationRegion moved.heap.inv hr
    obtain ⟨reg_, regMem, _, loR, hiR⟩ := rReg
    have dj := off reg_ regMem
    apply moved.heap.window.injective.apart (by rw [pos]; omega)
      (by rw [show S - 80 = root - BitVec.ofNat 64 1056 by dsimp [root, base]; bv_omega,
          moved.heap.window.at_ (k := 1056) (by decide)]
          have := moved.heap.window.low; have := slot.top
          dsimp only [root, base, S, s₀, Memory.userLimit, AddressSpace.userAddressLimit] at *; omega)
    rcases dj with l1 | r1
    · change reg_.base.toNat + reg_.len ≤ (reg (atPrefix l entry) .rsp - 80).toNat at l1
      exact .inl (by dsimp only; rw [pos]; omega)
    · change (reg (atPrefix l entry) .rsp - 80).toNat + 8 ≤ reg_.base.toNat at r1
      exact .inr (by dsimp only; rw [pos]; omega)
  have staticPush {p : Ptr} {bits : Nat} (hi : p.toNat + bits / 8 ≤ 0x419000) :
      memLoad y.machine.external p bits = memLoad sK.external p bits := by
    apply frPush.load (Nat.le_trans hi (by decide))
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    have pos := moved.heap.window.at_ (k := 1056) (by decide)
    rw [show S - 80 = root - BitVec.ofNat 64 1056 by dsimp [root, base]; bv_omega]
    have lowW := moved.heap.window.low
    have floorW := moved.layout.stackBase
    change 0x419000 ≤ root.toNat - 32712 at floorW
    exact moved.heap.window.injective.apart (Nat.le_trans hi (by decide))
      (by rw [pos]; have := slot.top
          dsimp only [root, base, S, s₀, Memory.userLimit, AddressSpace.userAddressLimit] at *; omega)
      (.inl (by dsimp only [root, base, S, s₀] at floorW ⊢; rw [pos]; omega))
  obtain ⟨_, ownFp, repFp, fdFp⟩ := fileK.stdio.heapFiles ⟨fp, .tokenizer⟩ List.mem_cons_self
  obtain ⟨unread, curK⟩ := fileK.cursor
  have repY : FileRep y.machine.external fp .tokenizer :=
    repFp.ofFields frPush.space (fun off bits fit =>
      FileHeap.fieldKept pushAlloc ownFp (Nat.le_trans fit (by decide)))
  have fdFpY : DescriptorIs y.machine.external 4 (.file l.ports.tokenizer) := by
    obtain ⟨tab, ent, desc, hft, hent, hof, htarg⟩ := fdFp
    have hftY : y.machine.external.currentFileTable? = some tab := by
      unfold KernelData.currentFileTable? KernelData.currentTask? KernelData.fileTable? KernelData.task?
      rw [curEqK, tasksEqK, ftEqK]
      exact hft
    exact ⟨tab, ent, desc, hftY, hent, by rw [ofEqK]; exact hof, htarg⟩
  have curY : File.Cursor y.machine.external fp l.ports.tokenizer Spec.Llama2c.tokBytes.toList
      (Build.filePos i + 8) unread :=
    curK.ofPayload repFp ownFp moved.heap.inv pushAlloc (curK.kernel.kept frPush)
  have pbEq (id : PipeId) : Llama2c.pipeBytes y.machine id = Llama2c.pipeBytes sK id := by
    simp only [Llama2c.pipeBytes, KernelData.pipe?, pipesEqK]
  have staticRep {p : Ptr} {kind : Musl.Stdio.FileKind} (hi : p.toNat + Musl.Stdio.fileBytes ≤ 0x419000)
      (rep : FileRep sK.external p kind) : FileRep y.machine.external p kind :=
    rep.ofFieldsWithFlags frPush.space
      (by unfold Musl.Stdio.field; rw [BitVec.add_zero, staticPush (by unfold Musl.Stdio.fileBytes at hi; omega)]; simpa [Musl.Stdio.field] using rep.flags)
      (fun off bits bound => by
        unfold Musl.Stdio.field
        have pos := LinuxUserProofs.toNat_add_ofNat (a := p) (n := Musl.Stdio.fileBytes)
          (Nat.le_trans hi (by decide)) (i := off) (by omega)
        exact staticPush (by rw [pos]; omega))
  have sInY : FileRep y.machine.external stdin .stdin := staticRep (by decide) fileK.stdio.staticIn
  have sOutY : FileRep y.machine.external stdout .stdout := staticRep (by decide) fileK.stdio.staticOut
  have sErrY : FileRep y.machine.external stderr .stderr := staticRep (by decide) fileK.stdio.staticErr
  refine ⟨pushAlloc, ⟨sInY, sOutY, sErrY, ?_, physY.pipe,
      by unfold field; exact (staticPush (by decide)).trans fileK.stdio.stderrLbf,
      ⟨frPush.readable fileK.stdio.noThreads.1, (staticPush (by decide)).trans fileK.stdio.noThreads.2⟩,
      ⟨frPush.readable fileK.stdio.needLocks.1, (staticPush (by decide)).trans fileK.stdio.needLocks.2⟩,
      ⟨frPush.readable fileK.stdio.listLock.1, (staticPush (by decide)).trans fileK.stdio.listLock.2⟩,
      ⟨frPush.readable fileK.stdio.listHead.1, frPush.writable fileK.stdio.listHead.2⟩,
      ?_, fileK.stdio.distinct, fileK.stdio.kinds, fileK.stdio.two, ?_,
      fun f hf g hg ne => by
        obtain rfl := List.mem_singleton.mp hf; obtain rfl := List.mem_singleton.mp hg; exact (ne rfl).elim,
      fun f hf r hr => Apart.of_space' frPush.space (fileK.stdio.staticApart f hf r hr),
      ?_, ?_⟩, ⟨unread, curY⟩, ?_⟩
  · intro pair hp
    obtain ⟨rd, eq⟩ := fileK.stdio.references pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨frPush.readable rd, (staticPush (by decide)).trans eq⟩
  · obtain ⟨hd, prev, next⟩ := fileK.stdio.links
    exact ⟨(staticPush (by decide)).trans hd,
      (FileHeap.fieldKept pushAlloc ownFp (by decide)).trans prev,
      (FileHeap.fieldKept pushAlloc ownFp (by decide)).trans next⟩
  · intro f hf; obtain rfl := List.mem_singleton.mp hf
    exact ⟨.inr rfl, ownFp, repY, fdFpY⟩
  · obtain ⟨n, buffered, bytes, eq⟩ := fileK.stdio.input
    have f8 : field y.machine.external stdin 8 64 = field sK.external stdin 8 64 := staticPush (by decide)
    have f16 : field y.machine.external stdin 16 64 = field sK.external stdin 16 64 := staticPush (by decide)
    refine ⟨n, buffered, ⟨by rw [f8, f16]; exact bytes.extent,
      fun ne => by rw [f8]; exact frPush.readable (bytes.readable ne),
      fun idx hidx => by
        rw [f8]
        have rb := fileK.stdio.staticIn.readBounds
        rcases rb with ⟨p0, l0⟩ | ⟨loB, _, hiB⟩
        · have ex := bytes.extent; rw [p0, l0] at ex; omega
        · have ex := bytes.extent
          have hiBuf : (field sK.external stdin 8 64).toNat + buffered.length ≤ 0x417be8 := by
            have hhi : (field sK.external stdin 16 64).toNat ≤ 0x417be8 := hiB; omega
          have pos := LinuxUserProofs.toNat_add_ofNat (a := field sK.external stdin 8 64)
            (n := buffered.length) (by unfold Memory.userLimit; omega) hidx
          exact (staticPush (by rw [pos]; omega)).trans (bytes.bytes idx hidx)⟩,
      by rw [pbEq]; exact eq⟩
  · change (Llama2c.pipeBytes y.machine l.ports.sink).length +
      ((field y.machine.external stdout 40 64).toNat - (field y.machine.external stdout 56 64).toNat) +
      ((field y.machine.external stderr 40 64).toNat - (field y.machine.external stderr 56 64).toNat) ≤ _
    rw [pbEq,
      show field y.machine.external stdout 40 64 = field sK.external stdout 40 64 from staticPush (by decide),
      show field y.machine.external stdout 56 64 = field sK.external stdout 56 64 from staticPush (by decide),
      show field y.machine.external stderr 40 64 = field sK.external stderr 40 64 from staticPush (by decide),
      show field y.machine.external stderr 56 64 = field sK.external stderr 56 64 from staticPush (by decide)]
    exact fileK.stdio.budget
  · exact fileK.pristine.ofFields (pbEq _) (pbEq _)
      (by unfold field; rw [staticPush (by decide), staticPush (by decide)]; exact fileK.pristine.empty)
      (fun f hf off ho => by
        unfold field
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ho
        rcases hf with rfl | rfl <;> rcases ho with rfl | rfl <;> exact staticPush (by decide))

private theorem pieceMallocPostFrame {l entry H₀ ds finish J J' fp i w o rs pages}
    {y y1 : State image}
    (slot : TokenizerSlot l H₀ (atPrefix l entry))
    (frame80 : TokFrame l entry H₀ ds J y.machine 80)
    (hereY : HeapHere (heapEnv l) J 0x418078 (pieceKeep (atPrefix l entry)) y.machine.external
      (reg (atPrefix l entry) .rsp + 8 + 968) 32712 56)
    (paid : TablePayment l ds finish
      ⟨⟨w, y.machine.external⟩, heapEnv l, J, 0x418078, pieceKeep (atPrefix l entry)⟩ o rs J' pages)
    (scratchFloor : 0x419000 ≤
      (scratchBase ⟨⟨w, y.machine.external⟩, heapEnv l, J, 0x418078, pieceKeep (atPrefix l entry)⟩).toNat)
    (outStore : o.store = y1.machine.external)
    (entryAllocs : ∀ r ∈ H₀.allocs, r ∈ J.allocs)
    (curY : y.machine.external.current = some l.tid)
    (rsp1 : reg y1.machine .rsp = reg (atPrefix l entry) .rsp - BitVec.ofNat 64 72)
    (rbp1 : reg y1.machine .rbp = reg (atPrefix l entry) .rsp + 8 + 368)
    (fs1 : Llama2c.word (argsOf (Machine.ThreadContext.capture y1.machine)) 53 = 0x418078)
    (df1 : (argsOf (Machine.ThreadContext.capture y1.machine))[22].get 1 = 0)
    (re1 : Reentry y1.machine)
    (fileY : FileStateAt l J y.machine fp (Build.filePos i + 8))
    (phys1 : AllocatorReplies.PhysicalFacts l y1.machine) :
    TokFrame l entry H₀ finish J' y1.machine 72 ∧
      FileStateAt l J' y1.machine fp (Build.filePos i + 8) := by
  let s₀ := atPrefix l entry
  let S := reg s₀ .rsp
  let base := S + 8
  let root := base + 968
  let hc : HeapCall := ⟨⟨w, y.machine.external⟩, heapEnv l, J, 0x418078, pieceKeep s₀⟩
  have saveMem : (S - 80, 1112) ∈ hc.keep := List.mem_cons_self
  have modelMem : (modelBase y.machine.external base, mappingLength) ∈ hc.keep := by
    rw [modelBaseKept frame80]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have frameSub : ∀ r ∈ frameKeep s₀, r ∈ hc.keep :=
    fun r hr => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)
  have bankKeep : BytesKept y.machine.external o.store [(base, 976)] := by
    intro r hr idx hidx
    obtain rfl := List.mem_singleton.mp hr
    have addr : base + BitVec.ofNat 64 idx = (S - 80) + BitVec.ofNat 64 (88 + idx) := by
      dsimp [base]; rw [BitVec.ofNat_add]; bv_omega
    rw [addr]
    exact paid.post.keep (S - 80, 1112) saveMem (88 + idx) (by dsimp; omega)
  have built1 : TransformerMem l J' o.store base := by
    have field (j : Nat) (hj : j < 26) :
        transformerField o.store (base + 80) j = transformerField y.machine.external (base + 80) j := by
      unfold transformerField
      generalize hoff : (if j < 2 then 32 + 8 * j else if j < 9 then 48 + 8 * j else if j = 9 then 128 else 136 + 8 * (j - 10)) = off
      have small : off ≤ 256 := by subst hoff; split <;> (try split) <;> (try split) <;> omega
      dsimp only
      rw [show base + 80 + BitVec.ofNat 64 off = base + BitVec.ofNat 64 (80 + off) by rw [BitVec.ofNat_add]; bv_omega]
      exact FileHeap.fieldKept bankKeep List.mem_cons_self (by omega)
    have load (off bits : Nat) (fit : 80 + off + bits / 8 ≤ 976) :
        memLoad o.store (base + 80 + BitVec.ofNat 64 off) bits =
          memLoad y.machine.external (base + 80 + BitVec.ofNat 64 off) bits := by
      rw [show base + 80 + BitVec.ofNat 64 off = base + BitVec.ofNat 64 (80 + off) by rw [BitVec.ofNat_add]; bv_omega]
      exact FileHeap.fieldKept bankKeep List.mem_cons_self fit
    refine ⟨?_, ?_, ?_, (load 264 32 (by decide)).trans frame80.built.fd,
      FileHeap.descriptors paid.post.frame 3 (.inl ⟨_, rfl⟩) frame80.built.descriptor,
      (load 280 64 (by decide)).trans frame80.built.length, ?_⟩
    · intro j hj; rw [field j hj]
      exact (frame80.built.owns j hj).imp_right fun ⟨n, mem⟩ => ⟨n, paid.keepsAllocation _ mem⟩
    · intro j hj k' hk'; rw [field j hj, field k' (by omega)]
      exact frame80.built.distinct j hj k' hk'
    · rw [field 9 (by decide)]; exact frame80.built.classifier
    · have ptr : modelBase o.store base = modelBase y.machine.external base := load 272 64 (by decide)
      rw [ptr]; exact mappingAfterTable frame80.built.mapping modelMem paid.post
  obtain ⟨_, resident⟩ := (built1.owns 9 (by decide)).resolve_left built1.classifier
  have nextHeapFull := Build.mainHeapFromPost frame80.layout hereY paid.post resident
  have nextHeap : HeapHere (heapEnv l) J' 0x418078 (frameKeep s₀) o.store root 32712 56 :=
    keepSub nextHeapFull frameSub
  have saveRead : Readable y.machine.external (S - 80) 1112 := hereY.keepMapped _ saveMem
  have saveTop : (S - 80).toNat + 1112 ≤ AddressSpace.userAddressLimit := by
    have pos := hereY.window.at_ (k := 1056) (by decide)
    rw [show S - 80 = root - BitVec.ofNat 64 1056 by dsimp [root, base]; bv_omega, pos]
    have := hereY.window.low; have := slot.top; dsimp only [root, base, S, s₀] at *; omega
  obtain ⟨saved1, ret1⟩ :=
    tableSavedAfter frame80 paid.post rfl outStore.symm saveMem saveRead saveTop
  obtain ⟨shutdown1, tid1⟩ :=
    tableExitAfter hereY.inv paid.post frame80.layout (by omega) frame80.shutdown frame80.tid
  have before1 : BeforeChat o.store := by
    have ld (p : Ptr) (off bits : Nat) (posB : 0 < bits / 8)
        (lo : 0x416fa0 ≤ p.toNat) (hi : p.toNat + off + bits / 8 ≤ 0x417400) :
        field o.store p off bits = field y.machine.external p off bits := by
      unfold field
      have pos := LinuxUserProofs.toNat_add_ofNat (a := p) (n := off + bits / 8)
        (Nat.le_trans (by omega : p.toNat + (off + bits / 8) ≤ 0x417400) (by decide))
        (i := off) (by omega)
      exact dataLoadAfterHeap hereY.inv paid.post scratchFloor (by rw [pos]; omega)
        (by rw [pos]; omega) (.inl (by rw [pos]; omega)) (.inl (by rw [pos]; omega))
    exact frame80.beforeChat.ofFields
      (ld stdin 8 64 (by decide) (by decide) (by decide))
      (ld stdin 16 64 (by decide) (by decide) (by decide))
      (ld stderr 144 32 (by decide) (by decide) (by decide))
  have kept1 : BytesKept s₀.external y1.machine.external (frameKeep s₀) := fun r hr idx hidx =>
    (outStore ▸ paid.post.keep r (frameSub r hr) idx hidx).trans (frame80.kept r hr idx hidx)
  have fresh1 : ∀ a ∈ J'.allocs, a ∉ H₀.allocs → ∀ j < 26,
      transformerField s₀.external (base + 80) j ≠ a.1 :=
    paid.fresh slot.transformerMem entryAllocs frame80.fresh
  have kernel1 : KernelFacts l y1.machine :=
    kernelAfterHeap frame80.kernel curY hereY.inv.1 rfl rfl outStore.symm paid.post
  have frame1 : TokFrame l entry H₀ finish J' y1.machine 72 :=
    ⟨rsp1, rbp1, saved1, ret1, fs1, df1, outStore ▸ nextHeap, frame80.layout, kept1,
     outStore ▸ built1, fresh1, frame80.row.trans paid.walk.prefix,
     .append (frame80.walk.extendFinish paid.walk.prefix) paid.walk, kernel1, re1,
     outStore ▸ shutdown1, outStore ▸ tid1,
     fun cold => (initOfAlloc paid.post.inv resident cold).elim, outStore ▸ before1⟩
  have stdio1 := stdioInv_afterHeap frame80.layout hereY.inv paid.post
    nextHeap.window.injective paid.kept
    paid.keepsAllocation rfl outStore scratchFloor phys1.pipe fileY.stdio
  obtain ⟨_, ownFpY, repFpY, _⟩ := fileY.stdio.heapFiles ⟨fp, .tokenizer⟩ List.mem_cons_self
  obtain ⟨unread, curFpY⟩ := fileY.cursor
  have cur1 : File.Cursor y1.machine.external fp l.ports.tokenizer Spec.Llama2c.tokBytes.toList
      (Build.filePos i + 8) unread :=
    outStore ▸ curFpY.afterMalloc (hc := hc) repFpY ownFpY hereY.inv paid.post paid.kept
  have pipesEq1 : y1.machine.external.pipes = y.machine.external.pipes := by
    rw [← outStore, paid.post.frame.pipes]
  have pbEq1 (id : PipeId) : Llama2c.pipeBytes y1.machine id = Llama2c.pipeBytes y.machine id := by
    simp only [Llama2c.pipeBytes, KernelData.pipe?, pipesEq1]
  have ldLow (p : Ptr) (off bits : Nat) (posB : 0 < bits / 8)
      (lo : 0x416fa0 ≤ p.toNat) (hi : p.toNat + off + bits / 8 ≤ 0x417400) :
      field y1.machine.external p off bits = field y.machine.external p off bits := by
    rw [← outStore]; unfold field
    have pos := LinuxUserProofs.toNat_add_ofNat (a := p) (n := off + bits / 8)
      (Nat.le_trans (by omega : p.toNat + (off + bits / 8) ≤ 0x417400) (by decide))
      (i := off) (by omega)
    exact dataLoadAfterHeap hereY.inv paid.post scratchFloor (by rw [pos]; omega)
      (by rw [pos]; omega) (.inl (by rw [pos]; omega)) (.inl (by rw [pos]; omega))
  have pristine1 : Pristine l y1.machine :=
    fileY.pristine.ofFields (pbEq1 _) (pbEq1 _)
      (by rw [ldLow stdin 8 64 (by decide) (by decide) (by decide),
              ldLow stdin 16 64 (by decide) (by decide) (by decide)]
          exact fileY.pristine.empty)
      (fun f hf off ho => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ho
        rcases hf with rfl | rfl <;> rcases ho with rfl | rfl <;>
          exact ldLow _ _ 64 (by decide) (by decide) (by decide))
  exact ⟨frame1, ⟨stdio1, ⟨unread, cur1⟩, pristine1⟩⟩

set_option maxHeartbeats 800000 in
private theorem pieceMallocBuildPhase {l entry H₀ ds dsY finish J J' tables fp i v w o rs pages}
    {x y y1 : State image} {sK : KernelState}
    (slot : TokenizerSlot l H₀ (atPrefix l entry))
    (phase : LengthPhase l entry H₀ ds J x tables fp i v)
    (times : TimersExpired x.machine.external sK.external)
    (moved : TokFrame l entry H₀ ds J sK 72)
    (frame80 : TokFrame l entry H₀ dsY J y.machine 80)
    (hereY : HeapHere (heapEnv l) J 0x418078 (pieceKeep (atPrefix l entry)) y.machine.external
      (reg (atPrefix l entry) .rsp + 8 + 968) 32712 56)
    (paid : TablePayment l dsY finish
      ⟨⟨w, y.machine.external⟩, heapEnv l, J, 0x418078, pieceKeep (atPrefix l entry)⟩ o rs J' pages)
    (scratchFloor : 0x419000 ≤
      (scratchBase ⟨⟨w, y.machine.external⟩, heapEnv l, J, 0x418078, pieceKeep (atPrefix l entry)⟩).toNat)
    (frPush : KeptBytes sK.external y.machine.external [(reg (atPrefix l entry) .rsp - 80, 8)])
    (pipesEqK : y.machine.external.pipes = sK.external.pipes)
    (pushAlloc : BytesKept sK.external y.machine.external J.allocs)
    (frame1 : TokFrame l entry H₀ finish J' y1.machine 72)
    (file1 : FileStateAt l J' y1.machine fp (Build.filePos i + 8))
    (imgK : StdioImageFacts l sK)
    (outStore : o.store = y1.machine.external)
    (ex1 : (Ladder.trace P l.initial finish).ending = .exhausted)
    (state1 : atPrefix l finish = y1.machine)
    (ag1 : Agrees instrs.lifting y1)
    (run1 : Running y1 l.tid (Build.block 17 Fn.build_tokenizer.b17 o.values o.store entryStack))
    (only1 : OnlyTask y1.machine l.tid)
    (phys1 : AllocatorReplies.PhysicalFacts l y1.machine)
    (regs1 : Build.RecordRegs (mainCaller (atPrefix l entry)) i fp 0x418078 o.values)
    (r14_1 : Llama2c.word o.values 14 = Build.recordSlot v sK.external)
    (r15_1 : Llama2c.word o.values 15 = (Build.recordLen v sK.external).setWidth 64)
    (mxcsr1 : mxcsrControlBits ((argsOf (Machine.ThreadContext.capture y1.machine))[39].get 32) =
      mxcsrControlBits ((argsOf (Machine.ThreadContext.capture (atPrefix l entry)))[39].get 32))
    (lenK : Build.recordLen v sK.external = BitVec.ofNat 32 (Build.bytesAt i))
    (reqSize : (Llama2c.word w 7).toNat = Build.bytesAt i + 1)
    (reqSmall : Build.bytesAt i + 1 ≤ 28)
    (amortY : AmortizedReceipts l dsY i) :
    MallocPhase l entry H₀ finish J' y1 tables fp i o.values := by
  let s₀ := atPrefix l entry
  let S := reg s₀ .rsp
  let base := S + 8
  let root := base + 968
  let hc : HeapCall := ⟨⟨w, y.machine.external⟩, heapEnv l, J, 0x418078, pieceKeep s₀⟩
  have saveMem : (S - 80, 1112) ∈ hc.keep := List.mem_cons_self
  have zero1 : (Memory.space y1.machine.external).mappingAt? 0 = none := by
    have zK : (Memory.space sK.external).mappingAt? 0 = none := by
      rw [timersSpaceEq times]; exact phase.extra.zero
    have zY : Basic.PageZeroUnmapped y.machine.external := by
      unfold Basic.PageZeroUnmapped; rw [frPush.space]; exact zK
    exact outStore ▸ zY.afterHeap paid.post hereY.inv.1
  have staticPush {p : Ptr} {bits : Nat} (hi : p.toNat + bits / 8 ≤ 0x419000) :
      memLoad y.machine.external p bits = memLoad sK.external p bits := by
    apply frPush.load (Nat.le_trans hi (by decide))
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    have pos := moved.heap.window.at_ (k := 1056) (by decide)
    rw [show S - 80 = root - BitVec.ofNat 64 1056 by dsimp [root, base]; bv_omega]
    have lowW := moved.heap.window.low
    have floorW := moved.layout.stackBase
    change 0x419000 ≤ root.toNat - 32712 at floorW
    exact moved.heap.window.injective.apart (Nat.le_trans hi (by decide))
      (by rw [pos]; have := slot.top
          dsimp only [root, base, S, s₀, Memory.userLimit, AddressSpace.userAddressLimit] at *; omega)
      (.inl (by dsimp only [root, base, S, s₀] at floorW ⊢; rw [pos]; omega))
  have imgY : RodataAtLaunch y.machine.external ∧ memLoad y.machine.external 0x416fd8 64 = 0x40ef2c := by
    refine ⟨⟨fun p n lo hi => frPush.readable (imgK.1.access p n lo hi), fun p lo hi => ?_,
      hereY.window.injective⟩, (staticPush (by decide)).trans imgK.2.1⟩
    have eqB : memByte y.machine.external p = memByte sK.external p := by
      apply frPush.bytes p (Nat.lt_of_lt_of_le (by omega : p.toNat < 0x419000) (by decide))
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      have pos := moved.heap.window.at_ (k := 1056) (by decide)
      rw [show S - 80 = root - BitVec.ofNat 64 1056 by dsimp [root, base]; bv_omega]
      have lowW := moved.heap.window.low
      have floorW := moved.layout.stackBase
      change 0x419000 ≤ root.toNat - 32712 at floorW
      exact moved.heap.window.injective.apart (Nat.le_trans (by omega : p.toNat + 1 ≤ 0x419000) (by decide))
        (by rw [pos]; have := slot.top
            dsimp only [root, base, S, s₀, Memory.userLimit, AddressSpace.userAddressLimit] at *; omega)
        (.inl (by dsimp only [root, base, S, s₀] at floorW ⊢; rw [pos]; omega))
    exact eqB.trans (imgK.1.byte p lo hi)
  have img1Pair := imageAfterHeap hereY.inv paid.post (by omega) imgY.1 imgY.2
  have stdioImage1 : StdioImageFacts l y1.machine := by
    refine ⟨outStore ▸ img1Pair.1, outStore ▸ img1Pair.2, ?_⟩
    intro eof
    have f0 : field y1.machine.external stdin 0 32 = field sK.external stdin 0 32 := by
      rw [← outStore]
      have h1 : field o.store stdin 0 32 = field y.machine.external stdin 0 32 := by
        unfold field; rw [BitVec.add_zero]
        exact dataLoadAfterHeap hereY.inv paid.post scratchFloor (by decide) (by decide)
          (.inl (by decide)) (.inl (by decide))
      have h2 : field y.machine.external stdin 0 32 = field sK.external stdin 0 32 := by
        unfold field; rw [BitVec.add_zero]; exact staticPush (by decide)
      exact h1.trans h2
    have pipes1K : y1.machine.external.pipes = sK.external.pipes := by
      rw [← outStore, paid.post.frame.pipes, pipesEqK]
    have pb : Llama2c.pipeBytes y1.machine l.ports.source = Llama2c.pipeBytes sK l.ports.source := by
      simp only [Llama2c.pipeBytes, KernelData.pipe?, pipes1K]
    rw [pb]
    exact imgK.2.2 (by rwa [f0] at eof)
  have entryAllocs1 : ∀ r ∈ H₀.allocs, r ∈ J'.allocs :=
    fun r hr => paid.keepsAllocation r (phase.extra.entryAllocs r hr)
  have allocKeptKY : BytesKept sK.external y1.machine.external J.allocs := fun r hr idx hidx =>
    (outStore ▸ paid.kept r hr idx hidx).trans (pushAlloc r hr idx hidx)
  have entryBytes1 : BytesKept s₀.external y1.machine.external H₀.allocs := fun r hr idx hidx =>
    (allocKeptKY r (phase.extra.entryAllocs r hr) idx hidx).trans
      ((timersMemByteEq times _).trans (phase.extra.entryBytes r hr idx hidx))
  have gs1 : Readable y1.machine.external 0x417324 4 ∧ memLoad y1.machine.external 0x417324 32 = 64 := by
    have gsK : Readable sK.external 0x417324 4 ∧ memLoad sK.external 0x417324 32 = 64 :=
      ⟨readableTimers phase.extra.gs.1 times, (timersMemLoadEq times 0x417324 32).trans phase.extra.gs.2⟩
    refine ⟨outStore ▸ FileHeap.foreignReadable (c := hc) hereY.inv paid.post
        (dataForeignAt (l := l) (by decide) (by decide)) (frPush.readable gsK.1), ?_⟩
    rw [← outStore]
    exact (dataLoadAfterHeap hereY.inv paid.post scratchFloor (by decide) (by decide)
      (.inl (by decide)) (.inl (by decide))).trans ((staticPush (by decide)).trans gsK.2)
  have objSave (off bits : Nat) (fit : off + bits / 8 ≤ 544) :
      memLoad y1.machine.external (base + 368 + BitVec.ofNat 64 off) bits =
        memLoad sK.external (base + 368 + BitVec.ofNat 64 off) bits := by
    have addr : base + 368 + BitVec.ofNat 64 off = (S - 80) + BitVec.ofNat 64 (456 + off) := by
      dsimp [base]; rw [BitVec.ofNat_add]; bv_omega
    have h1 : memLoad y1.machine.external (base + 368 + BitVec.ofNat 64 off) bits =
        memLoad y.machine.external (base + 368 + BitVec.ofNat 64 off) bits := by
      rw [← outStore, addr]
      exact FileHeap.fieldKept paid.post.keep saveMem (by omega)
    have h2 : memLoad y.machine.external (base + 368 + BitVec.ofNat 64 off) bits =
        memLoad sK.external (base + 368 + BitVec.ofNat 64 off) bits := by
      have dAddr : base + 368 + BitVec.ofNat 64 off = root - BitVec.ofNat 64 (600 - off) := by
        dsimp [root, base]; rw [← BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]; bv_omega
      rw [dAddr]
      have rd := moved.heap.window.readAt (k := 600 - off) (n := bits / 8) (by omega) (by omega)
      apply frPush.load rd.1
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      rw [show S - 80 = root - BitVec.ofNat 64 1056 by dsimp [root, base]; bv_omega]
      exact moved.heap.window.apartAt (by omega) (by decide) (by omega) (by dsimp only; decide)
        (.inr (by dsimp only; omega))
    exact h1.trans h2
  have objK : Build.Object sK.external (base + 368) tables := objectTimers phase.objectWords times
  have obj1 : Build.Object y1.machine.external (base + 368) tables := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show base + 368 = root - BitVec.ofNat 64 600 by dsimp [root, base]; bv_omega]
      exact frame1.heap.window.readAt (by decide) (by decide)
    · simpa using (objSave 0 64 (by decide)).trans (by simpa using objK.vocab)
    · exact (objSave 8 64 (by decide)).trans objK.scores
    · exact (objSave 16 64 (by decide)).trans objK.sorted
    · exact (objSave 24 32 (by decide)).trans objK.count
    · exact (objSave 28 32 (by decide)).trans objK.maximum
    · intro u
      have hu := u.toNat_lt
      have a0 : base + 368 + BitVec.ofNat 64 (2 * u.toNat) + 32 =
          base + 368 + BitVec.ofNat 64 (32 + 2 * u.toNat) := by rw [BitVec.ofNat_add]; bv_omega
      have a1 : base + 368 + BitVec.ofNat 64 (32 + 2 * u.toNat) + 1 =
          base + 368 + BitVec.ofNat 64 (32 + 2 * u.toNat + 1) := by
        rw [BitVec.ofNat_add]; bv_omega
      have bu := objK.byte u
      change memLoad sK.external (base + 368 + BitVec.ofNat 64 (2 * u.toNat) + 32) 8 = u.toBitVec ∧
        memLoad sK.external (base + 368 + BitVec.ofNat 64 (2 * u.toNat) + 32 + 1) 8 = 0 at bu
      change memLoad y1.machine.external (base + 368 + BitVec.ofNat 64 (2 * u.toNat) + 32) 8 = u.toBitVec ∧
        memLoad y1.machine.external (base + 368 + BitVec.ofNat 64 (2 * u.toNat) + 32 + 1) 8 = 0
      rw [a0, a1] at bu ⊢
      exact ⟨(objSave (32 + 2 * u.toNat) 8 (by omega)).trans bu.1,
        (objSave (32 + 2 * u.toNat + 1) 8 (by omega)).trans bu.2⟩
  have vocabEq : memLoad y1.machine.external (base + 368) 64 = memLoad sK.external (base + 368) 64 := by
    simpa using objSave 0 64 (by decide)
  have scoresEq : memLoad y1.machine.external (base + 368 + 8) 64 = memLoad sK.external (base + 368 + 8) 64 :=
    objSave 8 64 (by decide)
  have length1 : Build.recordLen o.values y1.machine.external = BitVec.ofNat 32 (Build.bytesAt i) := by
    unfold Build.recordLen
    have sp1 : Llama2c.word o.values 4 + 12 = (S - 80) + BitVec.ofNat 64 20 := by
      rw [regs1.stack, mainCaller_rsp]; dsimp only [S, s₀]; bv_omega
    have spV : Llama2c.word v 4 + 12 = (S - 80) + BitVec.ofNat 64 20 := by
      rw [phase.regs.stack, mainCaller_rsp]; dsimp only [S, s₀]; bv_omega
    rw [sp1, ← outStore]
    have h1 : memLoad o.store ((S - 80) + BitVec.ofNat 64 20) 32 =
        memLoad y.machine.external ((S - 80) + BitVec.ofNat 64 20) 32 :=
      FileHeap.fieldKept paid.post.keep saveMem (by decide)
    have h2 : memLoad y.machine.external ((S - 80) + BitVec.ofNat 64 20) 32 =
        memLoad sK.external ((S - 80) + BitVec.ofNat 64 20) 32 := by
      have dAddr : (S - 80) + BitVec.ofNat 64 20 = root - BitVec.ofNat 64 1036 := by
        dsimp [root, base]; bv_omega
      rw [dAddr]
      have rd := moved.heap.window.readAt (k := 1036) (n := 4) (by decide) (by decide)
      apply frPush.load rd.1
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      rw [show S - 80 = root - BitVec.ofNat 64 1056 by dsimp [root, base]; bv_omega]
      exact moved.heap.window.apartAt (by decide) (by decide) (by decide) (by dsimp only; decide)
        (.inr (by dsimp only; decide))
    exact h1.trans (h2.trans (by rw [← spV]; exact lenK))
  have r14Eq : Llama2c.word o.values 14 = Build.recordSlot o.values y1.machine.external := by
    rw [r14_1]; unfold Build.recordSlot
    rw [regs1.object, phase.regs.object, regs1.offset, phase.regs.offset]
    rw [show (mainCaller s₀).rsp - 600 = base + 368 by rw [mainCaller_rsp]; dsimp only [base, S, s₀]; bv_omega]
    rw [vocabEq]
  have r15Eq : Llama2c.word o.values 15 = BitVec.ofNat 64 (Build.bytesAt i) := by
    rw [r15_1, lenK]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have := (Build.recordBytes phase.inside).2.1
    omega
  have score1 : memLoad y1.machine.external (tables.score i) 32 = Build.scoreAt i := by
    have scMem := phase.tableAlloc.2
    have scEq := FileHeap.fieldKept (off := 4 * i) (bits := 32) allocKeptKY scMem (by have := phase.inside; omega)
    exact scEq.trans ((timersMemLoadEq times _ 32).trans phase.score)
  have tableAlloc1 : (tables.vocab = 0 ∨ (tables.vocab, 256000) ∈ J'.allocs) ∧
      (tables.scores, 128000) ∈ J'.allocs :=
    ⟨phase.tableAlloc.1.imp_right (paid.keepsAllocation _), paid.keepsAllocation _ phase.tableAlloc.2⟩
  have ptrKept {k' : Nat} (hk' : k' < i) (rec0 : Llama2c.BuildTokenizer.Records tables J x.machine.external i) :
      tables.ptr y1.machine.external k' = tables.ptr x.machine.external k' := by
    unfold Llama2c.BuildTokenizer.Tables.ptr Llama2c.BuildTokenizer.Tables.cell
    have h1 := FileHeap.fieldKept (off := 8 * k') (bits := 64) allocKeptKY rec0.vocab
      (by have := phase.inside; omega)
    exact h1.trans (timersMemLoadEq times _ 64)
  have records1 : i = 0 ∨ Llama2c.BuildTokenizer.Records tables J' y1.machine.external i := by
    rcases phase.records with rfl | rec0
    · exact .inl rfl
    · refine .inr ⟨rec0.bound, paid.keepsAllocation _ rec0.vocab, paid.keepsAllocation _ rec0.scores, ?_, ?_⟩
      · intro k' hk'
        have e0 := rec0.entries k' hk'
        have pEq := ptrKept hk' rec0
        have own1 := paid.keepsAllocation _ e0.owned
        have rd1 := (FileHeap.allocationAccess frame1.heap.inv own1).1
        have sc1 := (FileHeap.fieldKept (off := 4 * k') (bits := 32) allocKeptKY rec0.scores
          (by have := phase.inside; omega)).trans ((timersMemLoadEq times _ 32).trans e0.score)
        refine ⟨pEq ▸ own1, ⟨e0.string.1, pEq ▸ rd1, fun idx hidx => ?_⟩, sc1⟩
        rw [pEq]
        have b1 := FileHeap.fieldKept (off := idx) (bits := 8) allocKeptKY e0.owned
          (by simp only [List.length_append, List.length_singleton] at hidx; omega)
        exact b1.trans ((timersMemLoadEq times _ 8).trans (e0.string.2.2 idx hidx))
      · intro k1 hk1 k2 hk2 ne
        rw [ptrKept hk1 rec0, ptrKept hk2 rec0]
        exact rec0.distinct k1 hk1 k2 hk2 ne
  have separate1 : ∀ j < 26,
      let p := transformerField y1.machine.external (base + 80) j
      p ≠ 0 → p ≠ tables.vocab ∧ p ≠ tables.scores ∧ ∀ k' < i, p ≠ tables.ptr y1.machine.external k' := by
    intro j hj
    simp only
    rw [transformerFieldKept frame1.kept hj]
    have oldS := phase.separate j hj
    simp only at oldS
    rw [transformerFieldKept phase.frame.kept hj] at oldS
    intro nz
    obtain ⟨nv, ns, nps⟩ := oldS nz
    refine ⟨nv, ns, fun k' hk' => ?_⟩
    rcases phase.records with rfl | rec0
    · omega
    · rw [ptrKept hk' rec0]; exact nps k' hk'
  have outcome1 :
      Llama2c.word o.values 0 = 0 ∨
      (Llama2c.word o.values 0 ≠ 0 ∧ (Llama2c.word o.values 0, Build.bytesAt i + 1) ∈ J'.allocs ∧
        (∀ n, (Llama2c.word o.values 0, n) ∉ H₀.allocs) ∧
        Llama2c.word o.values 0 ≠ fp ∧ Llama2c.word o.values 0 ≠ tables.vocab ∧ Llama2c.word o.values 0 ≠ tables.scores ∧
        (∀ k' < i, Llama2c.word o.values 0 ≠ tables.ptr y1.machine.external k') ∧
        (∀ j < 26, transformerField y1.machine.external (base + 80) j ≠ Llama2c.word o.values 0) ∧
        PieceAccount l J' (i + 1) ∧ AmortizedReceipts l finish (i + 1)) := by
    rcases paid.result with ⟨z0, _⟩ | newA
    · exact .inl z0
    · right
      have nz0 : Llama2c.word o.values 0 ≠ 0 := newA.1
      have memNew : (Llama2c.word o.values 0, Build.bytesAt i + 1) ∈ J'.allocs := by
        rw [newA.2.1, reqSize]; exact List.mem_cons_self
      have sepOld : ∀ a ∈ J.allocs, Llama2c.word o.values 0 ≠ a.1 :=
        fun a ha => paid.separate nz0 ha
      have notH0 : ∀ n, (Llama2c.word o.values 0, n) ∉ H₀.allocs :=
        fun n hm => sepOld _ (phase.extra.entryAllocs _ hm) rfl
      have neFp : Llama2c.word o.values 0 ≠ fp :=
        sepOld _ (phase.file.stdio.heapFiles ⟨fp, .tokenizer⟩ List.mem_cons_self).2.1
      have neVoc : Llama2c.word o.values 0 ≠ tables.vocab := by
        rcases phase.tableAlloc.1 with zV | mV
        · rw [zV]; exact nz0
        · exact sepOld _ mV
      have neSco : Llama2c.word o.values 0 ≠ tables.scores := sepOld _ phase.tableAlloc.2
      have nePrev : ∀ k' < i, Llama2c.word o.values 0 ≠ tables.ptr y1.machine.external k' := by
        intro k' hk'
        rcases phase.records with rfl | rec0
        · omega
        · rw [ptrKept hk' rec0]; exact sepOld _ (rec0.entries k' hk').owned
      have neTr : ∀ j < 26, transformerField y1.machine.external (base + 80) j ≠ Llama2c.word o.values 0 := by
        intro j hj
        rw [transformerFieldKept frame1.kept hj]
        exact frame1.fresh _ memNew (notH0 _) j hj
      have acct1 : PieceAccount l J' (i + 1) :=
        phase.account.step reqSmall nz0 (reqSize ▸ paid.post.charge) paid.post.dataBase
      have raxNz : reg (atPrefix l finish) .rax ≠ 0 := paid.rax ▸ nz0
      have amort1 : AmortizedReceipts l finish (i + 1) :=
        amortY.ofMapperPop reqSmall raxNz (reqSize ▸ paid.receipt) (reqSize ▸ paid.paid)
      exact ⟨nz0, memNew, notH0, neFp, neVoc, neSco, nePrev, neTr, acct1, amort1⟩
  exact {
    inside := phase.inside
    exhausted := ex1
    state := state1
    agrees := ag1
    running := outStore ▸ run1
    only := only1
    regs := regs1
    r14 := r14Eq
    r15 := r15Eq
    frame := frame1
    heap := paid.heap
    file := file1
    physical := phys1
    zero := zero1
    fpNotEntry := phase.extra.fpNotEntry
    vocabNotEntry := by
      dsimp only
      have hv : memLoad y1.machine.external (reg (atPrefix l entry) .rsp + 8 + 368) 64 =
          memLoad x.machine.external (reg (atPrefix l entry) .rsp + 8 + 368) 64 :=
        vocabEq.trans (timersMemLoadEq times (base + 368) 64)
      rw [hv]; exact phase.extra.vocabNotEntry
    scoresNotEntry := by
      dsimp only
      have hs : memLoad y1.machine.external (reg (atPrefix l entry) .rsp + 8 + 368 + 8) 64 =
          memLoad x.machine.external (reg (atPrefix l entry) .rsp + 8 + 368 + 8) 64 :=
        scoresEq.trans (timersMemLoadEq times (base + 368 + 8) 64)
      rw [hs]; exact phase.extra.scoresNotEntry
    stdioImage := stdioImage1
    mxcsr := mxcsr1
    entryAllocs := entryAllocs1
    entryBytes := entryBytes1
    gs := gs1
    outcome := outcome1
    tableAlloc := tableAlloc1
    records := records1
    separate := separate1
    objectWords := obj1
    score := score1
    length := length1
    pipe := phase.pipe }

/-- Launch-uniform budget of Stage 3 (`pieceMalloc`: block 16 + public `malloc`). -/
noncomputable def pieceMallocCost (l : Launch) : Nat :=
  (callsBudget image "malloc" (mallocSpec replyRule) 0 + 1 + armedCount l.initial.external) +
    (6 + armedCount l.initial.external)

/-- **Stage 3 (`pieceMalloc`).** From `LengthPhase` at block 16 (`0x404480`), run
    block 16's 6 instructions and the public `malloc(bytesAt i + 1)` via
    `paidTableMalloc .piece`, delivering `MallocPhase` at block 17 (`0x404499`). -/
theorem pieceMallocStage {l entry H₀ ds J x tables fp i v b}
    (cut : CutState l .tokenizer entry H₀)
    (phase : LengthPhase l entry H₀ ds J x tables fp i v)
    (next : ∀ {finish J' y u}, MallocPhase l entry H₀ finish J' y tables fp i u →
      TokCont l entry finish y.machine b) :
    TokCont l entry ds x.machine (b + pieceMallocCost l) := by
  let s₀ := atPrefix l entry
  let S := reg s₀ .rsp
  let base := S + 8
  let root := base + 968
  let slot := cut.extra.1
  let M := callsBudget image "malloc" (mallocSpec replyRule) 0
  let A := armedCount l.initial.external
  have room0 : Build.Allocation.piece.room ⟨v, x.machine.external⟩ :=
    phase.regs.room (mainCaller_rsp s₀ ▸ phase.frame.heap.window)
  have src : PieceMallocSource l entry H₀ x v := ⟨⟨ds, J, phase.frame⟩, phase.extra.physical.safe, room0⟩
  have act0 : AtThread l.tid x (pieceMallocThread v x.machine.external) := ⟨phase.agrees, phase.running⟩
  have xv (j : Nat) (hj : j < Reg.count) (m : j ∈ ([4, 5, 22, 39, 53] : List Nat)) :
      (argsOf (Machine.ThreadContext.capture x.machine))[j] = v[j] := by
    rw [argsOf_get, Reg.ofContext_capture]
    exact (act0.relation.boundary.at_knows j j (liveB16 j m)).2.symm
  have walked := pieceMallocWalk (entry := entry) src phase.exhausted phase.state phase.agrees phase.running phase.only
    (b := b + (M + 1 + A))
    (fun {now y th} ppos agY runY onlyY pcY => by
      obtain ⟨p, k, w, rfl, outside, stateY, times, args, storedY, rfl, enteredY, activeY, onlyY'⟩ :=
        ppos.atEntry src runY pcY
      obtain ⟨moved, _⟩ := phase.frame.timers phase.extra.physical.safe times
      have physG : AllocatorReplies.PhysicalFacts l {x.machine with external := k} :=
        PhysicalFacts.timers phase.extra.physical times
      have v4 : Llama2c.word v 4 = S - BitVec.ofNat 64 72 := by
        rw [phase.regs.stack, mainCaller_rsp]; dsimp only [S, s₀]; bv_omega
      have slotEq : Build.slot v = S - 80 := by
        change Llama2c.word v 4 - 8 = S - 80; rw [v4]; bv_omega
      have stored' : y.machine.external = memStore k (S - 80) (0x404499 : BitVec 64) := by
        rw [storedY]; change _ = _; rw [← slotEq]
      have yv (j : Nat) (hj : j < Reg.count) (m : j ∈ ([4, 5, 22, 39, 53] : List Nat)) :
          (argsOf (Machine.ThreadContext.capture y.machine))[j] = w[j] := by
        rw [argsOf_get, Reg.ofContext_capture]
        exact (activeY.relation.boundary.at_knows j j (liveMalloc j m)).2.symm
      have rspY : reg y.machine .rsp = reg x.machine .rsp - 8 := by
        have e4 : reg y.machine .rsp = Llama2c.word w 4 :=
          (argsOf_get64 _ 4 (by decide)).symm.trans (congrArg (Value.get 64) (yv 4 (by decide) (by decide)))
        have x4 : reg x.machine .rsp = Llama2c.word v 4 :=
          (argsOf_get64 _ 4 (by decide)).symm.trans (congrArg (Value.get 64) (xv 4 (by decide) (by decide)))
        rw [e4, args.2.2.2.1, x4]
      have rbpY : reg y.machine .rbp = reg x.machine .rbp := by
        have e5 : reg y.machine .rbp = Llama2c.word w 5 :=
          (argsOf_get64 _ 5 (by decide)).symm.trans (congrArg (Value.get 64) (yv 5 (by decide) (by decide)))
        have x5 : reg x.machine .rbp = Llama2c.word v 5 :=
          (argsOf_get64 _ 5 (by decide)).symm.trans (congrArg (Value.get 64) (xv 5 (by decide) (by decide)))
        rw [e5, x5]; exact congrArg (Value.get 64) (args.2.2.2.2.get 5 (by decide) (by decide))
      have fsY : Llama2c.word (argsOf (Machine.ThreadContext.capture y.machine)) 53 =
          Llama2c.word (argsOf (Machine.ThreadContext.capture x.machine)) 53 := by
        change Value.get 64 _ = Value.get 64 _
        rw [yv 53 (by decide) (by decide), xv 53 (by decide) (by decide),
          args.2.2.2.2.get 53 (by decide) (by decide)]
      have dfY : (argsOf (Machine.ThreadContext.capture y.machine))[22].get 1 =
          (argsOf (Machine.ThreadContext.capture x.machine))[22].get 1 := by
        rw [yv 22 (by decide) (by decide), xv 22 (by decide) (by decide),
          args.2.2.2.2.get 22 (by decide) (by decide)]
      have mxcsrY : mxcsrControlBits ((argsOf (Machine.ThreadContext.capture y.machine))[39].get 32) =
          mxcsrControlBits ((argsOf (Machine.ThreadContext.capture s₀))[39].get 32) := by
        rw [yv 39 (by decide) (by decide), args.2.2.2.2.get 39 (by decide) (by decide),
          ← xv 39 (by decide) (by decide), phase.extra.mxcsr]
      have initJ : J.ctx.initDone ≠ 0 := by
        obtain ⟨_, ownFp, _, _⟩ := phase.file.stdio.heapFiles ⟨fp, .tokenizer⟩ List.mem_cons_self
        exact initOfAlloc phase.heap.inv ownFp
      have reY : Reentry y.machine := mallocReentry agY runY (ripOfPc agY runY pcY)
      have bank : BytesKept k y.machine.external (frameKeep s₀) := by
        rw [stored']; exact frameKeepPushed slot moved.heap.window
      have frame80 : TokFrame l entry H₀ (ds ++ p) J y.machine 80 :=
        (moved.push (s' := y.machine) stored' rfl rspY rbpY fsY dfY reY initJ bank slot.top).travel
          (outsideGap outside)
      have closedStart := phase.frame.outside cut.closed
      have gap0 := OrdinaryTravel.noReturn outside.noEntry closedStart.noCrossing
      have heapY : HeapAt l (ds ++ p) J :=
        heapOnMain phase.heap gap0 (by rw [stateY]; exact frame80.heap.inv)
      have closedY : heapCallsClosed l (ds ++ p) :=
        frame80.outside cut.closed
      have amortY : AmortizedReceipts l (ds ++ p) i := phase.extra.amortized.travel gap0
      have wrPush : Writable image.code k (S - 80) 8 := by
        rw [show S - 80 = root - BitVec.ofNat 64 1056 by dsimp [root, base]; bv_omega]
        exact moved.heap.window.writeAt (by decide) (by decide)
      have frPush : KeptBytes k y.machine.external [(S - 80, 8)] :=
        stored' ▸ KeptBytes.store k (S - 80) (0x404499 : BitVec 64)
      have filesY : Files k y.machine.external :=
        stored' ▸ Files.store ⟨physG.apart, rfl, fun _ _ _ _ => rfl⟩ wrPush
      obtain ⟨_, eqFr⟩ := frPush.eq
      have storeG : y.machine.external = {k with backing := y.machine.external.backing} := by
        rw [eqFr]
      have spaceG : Memory.space y.machine.external = Memory.space k := by rw [storeG]; rfl
      have pagesG : y.machine.external.backing.nextPage = k.backing.nextPage := frPush.nextPage
      have physY : AllocatorReplies.PhysicalFacts l y.machine :=
        physG.backing storeG ⟨filesY.2.1, filesY.2.2⟩
          ⟨fun q hq => pagesG ▸ physG.space.allocated.files q (filesY.2.1 ▸ hq),
           fun a q off found => pagesG ▸ physG.space.allocated.mapped a q off (spaceG ▸ found)⟩
          filesY.1
      have ⟨pushAlloc, fileY⟩ := pieceMallocPushFile slot moved (phase.file.timers times) frPush
        (by rw [storeG]) (by rw [storeG]) (by rw [storeG]) (by rw [storeG])
        (by rw [storeG]) (by rw [storeG]) physY
      let hc : HeapCall := ⟨⟨w, y.machine.external⟩, heapEnv l, J, 0x418078, pieceKeep s₀⟩
      have hereY : HeapHere (heapEnv l) J 0x418078 (pieceKeep s₀) y.machine.external root 32712 56 :=
        pieceKeepHeap frame80
      have spY : hc.call.rsp = root - 1056 := by
        change Llama2c.word w 4 = root - 1056
        rw [args.2.2.2.1, slotEq]; dsimp [root, base]; bv_omega
      have retWordY : hc.call.ret = 0x404499 := by
        change memLoad y.machine.external (Llama2c.word w 4) 64 = 0x404499
        rw [args.2.2.2.1, slotEq, stored']
        exact memLoad_memStore_kernel Img.code k (S - 80) (by decide) (by decide) 0x404499 wrPush
      have retableY : hc.call.Returnable :=
        ⟨spY ▸ hereY.window.readAt (k := 1056) (by decide) (by decide), retWordY ▸ (by decide)⟩
      have alignY : hc.call.rsp.toNat % 16 = 8 := by
        rw [spY, show (root - 1056).toNat = root.toNat - 1056 from hereY.window.at_ (k := 1056) (by decide)]
        have := hereY.window.low; have := slot.abi; dsimp only [root, base, S, s₀] at *; omega
      have lenK : Build.recordLen v k = BitVec.ofNat 32 (Build.bytesAt i) := by
        unfold Build.recordLen; rw [timersMemLoadEq times]; exact phase.length
      have reqSize : (Llama2c.word w 7).toNat = Build.bytesAt i + 1 := by
        have hsz := args.1
        change Llama2c.word w 7 = ((Build.recordLen v k) + 1).signExtend 64 at hsz
        rw [hsz, lenK, (Build.pieceSizeWord phase.inside).2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
        have := (Build.recordBytes phase.inside).2.1; omega
      have reqSmall : Build.bytesAt i + 1 ≤ 28 := by
        have := (Build.recordBytes phase.inside).2.1; omega
      have preY : (mallocSpec replyRule).pre hc w y.machine.external := by
        refine ⟨hereY.pre frame80.layout.codeEq rfl spY (by decide : 1056 + stackScratch ≤ 32712)
          (by decide) retableY
          ((congrArg (Value.get 64) (args.2.2.2.2.get 53 (by decide) (by decide))).trans phase.regs.fs)
          ((congrArg (Value.get 1) (args.2.2.2.2.get 22 (by decide) (by decide))).trans phase.regs.df)
          alignY frame80.layout.errnoOut ?_ (pieceKeepDisjointScratch slot frame80),
          heapReplyRule _⟩
        intro n hn _
        have eqN : n = Build.bytesAt i + 1 := by
          have e := Option.some.inj hn
          change (Llama2c.word w 7).toNat = n at e
          exact e.symm.trans reqSize
        subst eqN
        rw [Budget.need_small (by omega : Build.bytesAt i + 1 ≤ 57)]
        exact phase.account.room (Nat.le_of_lt phase.inside)
          (fun proc lim sel fl => frame80.kernel.dataLimit.soft sel fl) (by decide)
      have entered' : Thread.enterFn image "malloc" w y.machine.external
          (Build.frames 17 0x404499 entryStack) = some (pieceMallocTarget w (pieceMallocMem v k)) := by
        rw [storedY]; exact enteredY
      have topY : hc.call.rsp.toNat + 8 ≤ AddressSpace.userAddressLimit := by
        rw [spY, show (root - 1056).toNat = root.toNat - 1056 from hereY.window.at_ (k := 1056) (by decide)]
        have := hereY.window.low; have := slot.top; dsimp only [root, base, S, s₀] at *; omega
      have floorY : 0x401100 ≤ (reg y.machine .rsp).toNat := by
        have e4 : reg y.machine .rsp = hc.call.rsp :=
          (argsOf_get64 _ 4 (by decide)).symm.trans (congrArg (Value.get 64) (yv 4 (by decide) (by decide)))
        rw [e4, spY, show (root - 1056).toNat = root.toNat - 1056 from hereY.window.at_ (k := 1056) (by decide)]
        have := frame80.layout.stackBase
        change 0x419000 ≤ root.toNat - 32712 at this
        omega
      obtain ⟨pcM, diM, spM, wordAtM⟩ :=
        tableEntryRegisters preY entered' agY runY outside.exhausted stateY retWordY topY
      obtain ⟨_, _, stagedY, _, _⟩ := frame80.kernel.staged
      have fitsY : 3 + beforeSamplerPages + needPages (Llama2c.word hc.call.args 7).toNat ≤ 5368709120 / 4096 := by
        change 3 + beforeSamplerPages + needPages (Llama2c.word w 7).toNat ≤ _
        rw [reqSize, beforeSamplerPages_eq]
        have hnp := needSmallLe _ reqSmall
        omega
      have scratchFloor : 0x419000 ≤ (scratchBase hc).toNat := by
        have eqn : scratchBase hc = root - 2080 := by
          unfold scratchBase; rw [spY]; change root - 1056 - 1024 = root - 2080; bv_omega
        have addr : (root - 2080).toNat = root.toNat - 2080 := hereY.window.at_ (k := 2080) (by decide)
        rw [eqn, addr]
        have lowF := frame80.layout.stackBase
        change 0x419000 ≤ root.toNat - 32712 at lowF
        omega
      have paidCall := paidTableMalloc .piece (c := hc) (pages := beforeSamplerPages)
        preY entered' agY runY onlyY' floorY frame80.kernel.socketAbsent stagedY.zombies
        outside.exhausted stateY physY (congrArg BitVec.toNat diM.symm) heapY closedY
        (amortY.pageAllowance (Nat.le_of_lt phase.inside)) (firstHeap_dataBase_le l) fitsY
        (stateY ▸ frame80.kernel.dataLimit) rfl pcM wordAtM retWordY spM (b := b)
        (fun {q z rs o idx y1 J'} inside hist move ex1 state1 ag1 run1 only1 paid => by
          have outStore : o.store = y1.machine.external :=
            paid.stored.trans (congrArg (fun st : KernelState => st.external) state1)
          have phys1 : AllocatorReplies.PhysicalFacts l y1.machine := state1 ▸ paid.physical
          have hcEq : hc = ⟨Build.Allocation.piece.call ⟨v, k⟩ w, heapEnv l, J, 0x418078, pieceKeep s₀⟩ := by
            change (⟨⟨w, y.machine.external⟩, heapEnv l, J, 0x418078, pieceKeep s₀⟩ : HeapCall) =
              ⟨⟨w, pieceMallocMem v k⟩, heapEnv l, J, 0x418078, pieceKeep s₀⟩
            rw [storedY]
          obtain ⟨regs1, r14_1, r15_1⟩ := phase.regs.afterMalloc args (hcEq ▸ paid.post)
          have act1 : AtThread l.tid y1 (Build.block 17 Fn.build_tokenizer.b17 o.values o.store entryStack) :=
            ⟨ag1, run1⟩
          have v1 (j : Nat) (hj : j < Reg.count) (m : j ∈ ([0, 3, 4, 5, 12, 13, 14, 15, 22, 39, 53] : List Nat)) :
              (argsOf (Machine.ThreadContext.capture y1.machine))[j] = o.values[j] := by
            rw [argsOf_get, Reg.ofContext_capture]
            exact (act1.relation.boundary.at_knows j j (liveB17 j m)).2.symm
          have rsp1 : reg y1.machine .rsp = S - BitVec.ofNat 64 72 := by
            have e := (argsOf_get64 _ 4 (by decide)).symm.trans (congrArg (Value.get 64) (v1 4 (by decide) (by decide)))
            exact e.trans (regs1.stack.trans (by rw [mainCaller_rsp]; dsimp only [S, s₀]; bv_omega))
          have rbp1 : reg y1.machine .rbp = base + 368 := by
            have e := (argsOf_get64 _ 5 (by decide)).symm.trans (congrArg (Value.get 64) (v1 5 (by decide) (by decide)))
            exact e.trans (regs1.object.trans (by rw [mainCaller_rsp]; dsimp only [base, S, s₀]; bv_omega))
          have fs1 : Llama2c.word (argsOf (Machine.ThreadContext.capture y1.machine)) 53 = 0x418078 := by
            change Value.get 64 _ = _; rw [v1 53 (by decide) (by decide)]; exact regs1.fs
          have df1 : (argsOf (Machine.ThreadContext.capture y1.machine))[22].get 1 = 0 := by
            rw [v1 22 (by decide) (by decide)]; exact regs1.df
          have mxcsr1 : mxcsrControlBits ((argsOf (Machine.ThreadContext.capture y1.machine))[39].get 32) =
              mxcsrControlBits ((argsOf (Machine.ThreadContext.capture s₀))[39].get 32) := by
            rw [v1 39 (by decide) (by decide)]
            have c := congrArg Prod.snd paid.post.returns.2.2.2.2.2.2.2.2
            simp only [savedControls] at c
            rw [c, ← yv 39 (by decide) (by decide), mxcsrY]
          have pc17 : y1.machine.RIP = 0x404499 := by
            have p17 : Thread.pc image (Build.block 17 Fn.build_tokenizer.b17 o.values o.store entryStack) =
                some 0x404499 := by
              rw [builderPc rfl]; rfl
            exact ripOfPc ag1 run1 p17
          have re1 : Reentry y1.machine := LoopPC.b17.reentry ag1 run1 pc17
          have ⟨frame1, file1⟩ := pieceMallocPostFrame slot frame80 hereY paid scratchFloor outStore
            phase.extra.entryAllocs runY.current rsp1 rbp1 fs1 df1 re1 fileY phys1
          exact next (pieceMallocBuildPhase slot phase times moved frame80 hereY paid scratchFloor
            frPush (by rw [storeG]) pushAlloc frame1 file1 (phase.extra.stdioImage.timers times)
            outStore ex1 state1 ag1 run1 only1 phys1 regs1 r14_1 r15_1 mxcsr1 lenK reqSize reqSmall amortY))
      exact indexedToCutWeaken (c := b + (M + 1 + A)) paidCall
        (by
          have := frame80.kernel.armedBound
          change b + (M + 1 + armedCount y.machine.external) ≤ b + (M + 1 + A)
          omega))
  exact indexedToCutWeaken walked (by
    have := phase.frame.kernel.armedBound
    unfold pieceMallocCost; dsimp only [M, A]; omega)

end ProvableZdr.Llama2c.BuildTokenizer.Machine
