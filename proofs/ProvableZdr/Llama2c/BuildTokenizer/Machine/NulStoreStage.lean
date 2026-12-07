import ProvableZdr.Llama2c.BuildTokenizer.Machine.LoopExtra
import ProvableZdr.Llama2c.BuildTokenizer.Machine.PieceMallocStage
import ProvableZdr.Llama2c.BuildTokenizer.RecordFinish
import ProvableZdr.Llama2c.BuildTokenizer.BuildTerminatorState
import ProvableZdr.Llama2c.BuildTokenizer.BuildRecord

/-! Stage 5 of the tokenizer record loop (`nulStore`):
- Block 19 (`Build.finishPiece` / `PieceRead.finish`, 7 instructions) as a
  timer-aware span (`nulStoreWalk`), writing the NUL byte `0 : BitVec 8` to
  `Build.finalByte tables k i`, advancing `rbx` by 4, and branching to block 12
  (`0x404440`, next record) or block 20 (`0x4044d3`, `fclose` at record 32,000);
- Full reconstruction of `LoopHead (LoopFileState l entry H₀) (TokFrame l entry H₀) l entry ds' (i + 1) J fp`,
  preserving `HeapInv` (via `allocSafe`), `Records ... (i + 1)` (via
  `PieceRead.finish`), `FileStateAt`, `Object`, `separate`, and `LoopExtra`. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Llama2c.Main.Cleanup
open Mallocng ScratchDepth.Interior Musl.Stdio Img Llama2c.Calls Llama2c.MapWeights
open Composition.CallLegs.LocalExpiry
open Prelude.Execution.CallingConvention (mxcsrControlBits)

set_option maxRecDepth 16000

/-! ### Phase input for Stage 5 (`PiecePhase`) -/

/-- State at block 19 (`0x4044b5`) immediately after a successful piece `fread`
    for record `i < 32000`. Ready for `PieceRead.finish` and `nulStoreStage`. -/
structure PiecePhase (l : Launch) (entry : List Decision) (H₀ : HeapState)
    (ds : List Decision) (J : HeapState) (x : State image)
    (tables : Llama2c.BuildTokenizer.Tables) (fp : Ptr) (i : Nat) (v : Regs) : Prop where
  inside : i < 32000
  exhausted : (Ladder.trace P l.initial ds).ending = .exhausted
  state : atPrefix l ds = x.machine
  agrees : Agrees instrs.lifting x
  running : Running x l.tid (Build.block 19 Fn.build_tokenizer.b19 v x.machine.external entryStack)
  only : OnlyTask x.machine l.tid
  regs : Build.RecordRegs (mainCaller (atPrefix l entry)) i fp 0x418078 v
  frame : TokFrame l entry H₀ ds J x.machine 72
  heap : HeapAt l ds J
  account : PieceAccount l J (i + 1)
  file : FileStateAt l J x.machine fp (Build.filePos (i + 1))
  extra : LoopExtra l entry H₀ ds J x.machine fp (i + 1)
  piece : Build.PieceRead tables J v x.machine.external i
  pieceNotEntry : ∀ n, (tables.ptr x.machine.external i, n) ∉ H₀.allocs
  pieceNeFp : tables.ptr x.machine.external i ≠ fp
  pieceNeVocab : tables.ptr x.machine.external i ≠ tables.vocab
  pieceNeScores : tables.ptr x.machine.external i ≠ tables.scores
  pieceSeparate : ∀ j < 26,
    transformerField x.machine.external (reg (atPrefix l entry) .rsp + 8 + 80) j ≠
      tables.ptr x.machine.external i
  separate : ∀ j < 26,
    let p := transformerField x.machine.external (reg (atPrefix l entry) .rsp + 8 + 80) j
    p ≠ 0 → p ≠ tables.vocab ∧ p ≠ tables.scores ∧ ∀ k < i, p ≠ tables.ptr x.machine.external k
  objectWords : Build.Object x.machine.external (reg (atPrefix l entry) .rsp + 8 + 368) tables
  pipe : PipeDevice l

/-! ### Block 19 timer-aware span (`nulStoreWalk`) -/

noncomputable abbrev nulThread (v : Regs) (m : KernelData) : Thread KernelData :=
  Build.block 19 Fn.build_tokenizer.b19 v m entryStack

noncomputable def nulNextThread (i : Nat) (w : Regs) (m : KernelData) : Thread KernelData :=
  if i + 1 = 32000 then Build.block 20 Fn.build_tokenizer.b20 w m entryStack
  else Build.block 12 Fn.build_tokenizer.b12 w m entryStack

def nulTarget (i : Nat) : BitVec 64 :=
  if i + 1 = 32000 then 0x4044d3 else 0x404440

private theorem nulNextPc (i : Nat) (w : Regs) (m : KernelData) :
    Thread.pc image (nulNextThread i w m) = some (nulTarget i) := by
  unfold nulNextThread nulTarget
  split
  · rw [builderPc rfl]; change some (place_build_tokenizer.pc _ (Fn.build_tokenizer.fn.code.firsts.get 20 + 0)) = _; decide +kernel
  · rw [builderPc rfl]; change some (place_build_tokenizer.pc _ (Fn.build_tokenizer.fn.code.firsts.get 12 + 0)) = _; decide +kernel

private theorem b19Len : ((Fn.build_tokenizer.ir place_build_tokenizer).counts 19).length = 7 := by
  decide +kernel

private theorem b19Body : BodyKeeps (Fn.build_tokenizer.b19 place_build_tokenizer) := by
  simp only [Fn.build_tokenizer.b19, BodyKeeps, and_true]
  repeat' constructor
  all_goals intro args m val k ev start h
  all_goals first
    | (change some (_, m) = some (val, k) at ev; cases ev; exact h)
    | (rw [exec_rip_kernel (by intro t; first | rfl |
        (simp only [addR64Imm8Effect_components, cmpR64R64Effect_components]; rfl))] at ev
       cases ev; exact h)
    | (rw [exec_load_kernel (by intro t; first | rfl |
        (simp only [movR64M64Effect_components, movsxdR64M32Effect_components]; rfl))] at ev
       split at ev <;> cases ev; exact h)
    | skip
  all_goals
    erw [exec_store_kernel (by intro t; simp only [movM8Imm8Effect_components, storeEffect_components]; rfl)] at ev
    simp only [movM8Imm8Effect, applyWrites_storeEffect_external_on, Op.state_external_kernel] at ev
    split at ev <;> cases ev
    exact h.store (by assumption)

private theorem nulInside {i v m t j} (path : StepsN image j (nulThread v m) t) (lt : j < 7)
    (apart : Basic.Space.FilesApart m) :
    t.fn = "build_tokenizer" ∧ ExpiryLocal code t.cursor.body ∧ Thread.pc image t ≠ some (nulTarget i) ∧
      Files m t.cursor.store := by
  have inside : (nulThread v m).index + j <
      ((Fn.build_tokenizer.ir place_build_tokenizer).counts (nulThread v m).label).length := by
    change 0 + j < ((Fn.build_tokenizer.ir place_build_tokenizer).counts 19).length
    rw [b19Len]; omega
  obtain ⟨fn, label, index, loc⟩ := localInsideBlock path Build.lookup inside (Locality.b19 _ _)
  have fs := insideBlock path Build.lookup inside b19Body ⟨apart, rfl, fun _ _ _ _ => rfl⟩
  refine ⟨fn, loc, ?_, fs.2⟩
  rw [builderPc fn, label, index,
    show (nulThread v m).label = 19 from rfl,
    show (nulThread v m).index = 0 from rfl]
  unfold nulTarget
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> split <;> decide +kernel

private theorem pieceReadTimers {tables J v i} {a b : KernelData}
    {E} (inv : HeapInv E b J) (h : Build.PieceRead tables J v a i) (times : TimersExpired a b) :
    Build.PieceRead tables J v b i := by
  have ptr (j) : tables.ptr b j = tables.ptr a j := timersMemLoadEq times _ 64
  exact ⟨h.inside, h.prior.acrossHeap inv (fun _ hx => hx) (fun _ _ _ _ => timersMemByteEq times _),
    h.index, h.limit, readableTimers h.readLength times, (timersMemLoadEq times _ 32).trans h.length,
    readableTimers h.readTable times, (timersMemLoadEq times _ 64).trans h.table,
    ptr i ▸ h.owned, fun j hj => by rw [ptr j, ptr i]; exact h.fresh j hj,
    (timersMemLoadEq times _ 32).trans h.score,
    fun j hj => by rw [ptr i, timersMemLoadEq times]; exact h.bytes j hj⟩

private theorem pieceReadApart {tables J v k i E}
    (h : Build.PieceRead tables J v k i) (inv : HeapInv E k J) (inj : AllInjective k)
    (neVoc : tables.ptr k i ≠ tables.vocab) (neSco : tables.ptr k i ≠ tables.scores) :
    Llama2c.BuildTokenizer.RecordsApart tables k i [(Build.finalByte tables k i, 1)] ∧
      Apart k (tables.cell i) 8 (Build.finalByte tables k i) 1 ∧
      Apart k (tables.score i) 4 (Build.finalByte tables k i) 1 := by
  have hi := h.inside
  have rdP := (FileHeap.allocationAccess inv h.owned).1
  have last : (Build.finalByte tables k i).toNat = (tables.ptr k i).toNat + (Calls.Tokenizer.piece i).length :=
    toNat_add_ofNat rdP.1 (Nat.lt_succ_self _)
  have subF : Within (Build.finalByte tables k i, 1) (tables.ptr k i, (Calls.Tokenizer.piece i).length + 1) := by
    unfold Within; dsimp only; rw [last]; omega
  have limF : (Build.finalByte tables k i).toNat + 1 ≤ Memory.userLimit := Nat.le_trans subF.2 rdP.1
  have rdV := (FileHeap.allocationAccess inv h.prior.vocab).1
  have rdS := (FileHeap.allocationAccess inv h.prior.scores).1
  have vocDj := FileHeap.allocationApart inv h.prior.vocab h.owned neVoc.symm
  have scoDj := FileHeap.allocationApart inv h.prior.scores h.owned neSco.symm
  have cellAt (j : Nat) (hj : j < 32000) : Apart k (tables.cell j) 8 (Build.finalByte tables k i) 1 := by
    have pos := toNat_add_ofNat rdV.1 (i := 8 * j) (by omega)
    have subC : Within (tables.cell j, 8) (tables.vocab, 256000) := by unfold Within; dsimp only [Tables.cell]; rw [pos]; omega
    exact inj.apart (Nat.le_trans subC.2 rdV.1) limF (NumDisjoint.within subC subF vocDj)
  have scoreAt_ (j : Nat) (hj : j < 32000) : Apart k (tables.score j) 4 (Build.finalByte tables k i) 1 := by
    have pos := toNat_add_ofNat rdS.1 (i := 4 * j) (by omega)
    have subS : Within (tables.score j, 4) (tables.scores, 128000) := by unfold Within; dsimp only [Tables.score]; rw [pos]; omega
    exact inj.apart (Nat.le_trans subS.2 rdS.1) limF (NumDisjoint.within subS subF scoDj)
  refine ⟨⟨fun j hj r hr => by obtain rfl := List.mem_singleton.mp hr; exact cellAt j (by omega),
      fun j hj r hr => by obtain rfl := List.mem_singleton.mp hr; exact scoreAt_ j (by omega),
      fun j hj r hr => by
        obtain rfl := List.mem_singleton.mp hr
        have ownJ := (h.prior.entries j hj).owned
        have rdJ := (FileHeap.allocationAccess inv ownJ).1
        exact inj.apart rdJ.1 limF (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ subF
          (FileHeap.allocationApart inv ownJ h.owned (h.fresh j hj)))⟩,
    cellAt i hi, scoreAt_ i hi⟩

private theorem nulProgram {tables J v k i E}
    (h : Build.PieceRead tables J v k i) (inv : HeapInv E k J) (codeEq : E.code = image.code)
    (inj : AllInjective k) (neVoc : tables.ptr k i ≠ tables.vocab) (neSco : tables.ptr k i ≠ tables.scores) :
    let m' := memStore k (Build.finalByte tables k i) (0 : BitVec 8)
    ∃ w, StepsN image 7 (nulThread v k) (nulNextThread i w m') ∧
      Llama2c.word w 3 = BitVec.ofNat 64 (4 * (i + 1)) ∧ RegistersKeptBut [0, 2, 3, 19] v w ∧
      Llama2c.BuildTokenizer.Records tables J m' (i + 1) := by
  obtain ⟨away, cellAp, scoreAp⟩ := pieceReadApart h inv inj neVoc neSco
  obtain ⟨w, step, bx, kept, recs⟩ := h.finish inv codeEq inj entryStack away cellAp scoreAp
  have path := StepsN.of_blockStep (F := Fn.build_tokenizer.ir place_build_tokenizer) Build.lookup step
  have len : max 1 (((Fn.build_tokenizer.ir place_build_tokenizer).counts 19).length - 0) = 7 := by
    rw [b19Len]; decide
  exact ⟨w, len ▸ path, bx, kept, recs⟩

private theorem nulEnd {tables J v k i E t}
    (h : Build.PieceRead tables J v k i) (inv : HeapInv E k J) (codeEq : E.code = image.code)
    (inj : AllInjective k) (neVoc : tables.ptr k i ≠ tables.vocab) (neSco : tables.ptr k i ≠ tables.scores)
    (path : StepsN image 7 (nulThread v k) t) :
    let m' := memStore k (Build.finalByte tables k i) (0 : BitVec 8)
    ∃ w, t = nulNextThread i w m' ∧
      Llama2c.word w 3 = BitVec.ofNat 64 (4 * (i + 1)) ∧ RegistersKeptBut [0, 2, 3, 19] v w ∧
      Llama2c.BuildTokenizer.Records tables J m' (i + 1) := by
  obtain ⟨w, walk, bx, kept, recs⟩ := nulProgram h inv codeEq inj neVoc neSco
  have rest := Musl.Fmt.Scan.stepsPrefix' path walk (Nat.le_refl _)
  simp only [Nat.sub_self] at rest
  cases rest
  exact ⟨w, rfl, bx, kept, recs⟩

private theorem nulNext {tables J v k i E t j}
    (h : Build.PieceRead tables J v k i) (inv : HeapInv E k J) (codeEq : E.code = image.code)
    (inj : AllInjective k) (neVoc : tables.ptr k i ≠ tables.vocab) (neSco : tables.ptr k i ≠ tables.scores)
    (path : StepsN image j (nulThread v k) t) (lt : j < 7) :
    ∃ t', t.step image = .next t' := by
  obtain ⟨w, walk, _⟩ := nulProgram h inv codeEq inj neVoc neSco
  exact firstInstruction (Musl.Fmt.Scan.stepsPrefix' path walk (by omega)) (by omega)

private structure NulSource (l : Launch) (entry : List Decision) (H₀ : HeapState)
    (J : HeapState) (tables : Llama2c.BuildTokenizer.Tables) (i : Nat) (x : State image) (v : Regs) : Prop where
  frame : ∃ ds, TokFrame l entry H₀ ds J x.machine 72
  safe : Llama2c.Safe l.initial x.machine l.tid l.ports
  piece : Build.PieceRead tables J v x.machine.external i
  neVoc : tables.ptr x.machine.external i ≠ tables.vocab
  neSco : tables.ptr x.machine.external i ≠ tables.scores

private theorem NulSource.retimed {l entry H₀ J tables i x v k}
    (src : NulSource l entry H₀ J tables i x v) (times : TimersExpired x.machine.external k) :
    KernelFacts l {x.machine with external := k} ∧
      Llama2c.Safe l.initial {x.machine with external := k} l.tid l.ports ∧
      HeapInv (heapEnv l) k J ∧ AllInjective k ∧
      Build.PieceRead tables J v k i ∧
      tables.ptr k i ≠ tables.vocab ∧ tables.ptr k i ≠ tables.scores := by
  obtain ⟨ds, frame⟩ := src.frame
  have moved := frame.timers src.safe times
  have ptrEq : tables.ptr k i = tables.ptr x.machine.external i := timersMemLoadEq times _ 64
  exact ⟨moved.1.kernel, moved.2, moved.1.heap.inv, moved.1.heap.window.injective,
    pieceReadTimers moved.1.heap.inv src.piece times, ptrEq ▸ src.neVoc, ptrEq ▸ src.neSco⟩

private def NulPos (l : Launch) (start : List Decision) (x : State image) (v : Regs)
    (now : List Decision) (y : State image) : Prop :=
  (∃ p, now = start ++ p ∧ OutsidePrefix l start p) ∧ atPrefix l now = y.machine ∧
  ∃ k t j, TimersExpired x.machine.external k ∧ StepsN image j (nulThread v k) t ∧ j ≤ 7 ∧
    AtThread l.tid y t ∧ OnlyTask y.machine l.tid

private theorem storedNul {v k t j} {y : State image} {tid}
    (path : StepsN image j (nulThread v k) t) (active : AtThread tid y t) :
    y.machine.external = {k with backing := y.machine.external.backing} := by
  rw [← active.relation.store]
  exact stepsN_store path

private theorem NulPos.inside {l entry H₀ J tables i start x v now y u}
    (src : NulSource l entry H₀ J tables i x v) (h : NulPos l start x v now y)
    (run : Running y l.tid u) (away : Thread.pc image u ≠ some (nulTarget i)) :
    ∃ k t j, TimersExpired x.machine.external k ∧ StepsN image j (nulThread v k) t ∧ j < 7 ∧
      AtThread l.tid y t ∧ OnlyTask y.machine l.tid ∧ u = t := by
  obtain ⟨_, _, k, t, j, times, path, le, active, only⟩ := h
  obtain rfl := runningUnique run active.running
  refine ⟨k, u, j, times, path, ?_, active, only, rfl⟩
  rcases Nat.lt_or_ge j 7 with lt | ge
  · exact lt
  · obtain rfl : j = 7 := by omega
    obtain ⟨_, _, invK, injK, pieceK, neV, neS⟩ := src.retimed times
    obtain ⟨w, rfl, _⟩ := nulEnd pieceK invK rfl injK neV neS path
    exact (away (nulNextPc i w _)).elim

private theorem NulPos.physical {l entry H₀ J tables i x v k t j} {y : State image}
    (src : NulSource l entry H₀ J tables i x v) (times : TimersExpired x.machine.external k)
    (path : StepsN image j (nulThread v k) t) (lt : j < 7) (active : AtThread l.tid y t) :
    t.fn = "build_tokenizer" ∧ Spec.Llama2c.Safe l.initial y.machine l.tid l.ports ∧
      (∀ id, y.machine.external.socket? id = none) ∧ NoExternalZombie y.machine.external := by
  obtain ⟨kernel, safe, _⟩ := src.retimed times
  have mem := storedNul path active
  obtain ⟨fn, _, _, files⟩ := nulInside (i := i) path lt kernel.filesApart
  refine ⟨fn, safeBacking safe mem (by rw [← active.relation.store]; exact files.2.2), fun id => ?_, ?_⟩
  · rw [mem]; exact kernel.socketAbsent id
  · obtain ⟨_, _, staged, _, _⟩ := kernel.staged
    exact staged.zombies.of_processes (by rw [mem])

private theorem NulPos.notBack {l entry H₀ J tables i start x v now y}
    (src : NulSource l entry H₀ J tables i x v) (h : NulPos l start x v now y)
    (s₀ : KernelState) (done_ : RowStop l .tokenizer s₀ y.machine) : False := by
  have rip : (Machine.ThreadContext.capture y.machine).RIP = 0x401220 := done_.1.1.1.rip
  obtain ⟨_, state, k, t, j, times, path, le, active, _⟩ := h
  have fn : t.fn = "build_tokenizer" := by
    rcases Nat.lt_or_ge j 7 with lt | ge
    · exact (nulInside (i := i) path lt (src.retimed times).1.filesApart).1
    · obtain rfl : j = 7 := by omega
      obtain ⟨_, _, invK, injK, pieceK, neV, neS⟩ := src.retimed times
      obtain ⟨w, rfl, _⟩ := nulEnd pieceK invK rfl injK neV neS path
      unfold nulNextThread; split <;> rfl
  exact builderNotAtBack active state.symm fn (state ▸ rip)

private noncomputable def nulSpan {l entry H₀ J tables i x v}
    (src : NulSource l entry H₀ J tables i x v) (start : List Decision) :
    Span l instrs .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) (nulTarget i) where
  holds := NulPos l start x v
  physical h := h.2.1
  safe h run away := by
    obtain ⟨k, t, j, times, path, lt, active, _, rfl⟩ := h.inside src run away
    exact (NulPos.physical src times path lt active).2.1
  network h run away id event := by
    obtain ⟨k, t, j, times, path, lt, active, _, rfl⟩ := h.inside src run away
    exact engine_network_absent id event ((NulPos.physical src times path lt active).2.2.1 id)
  zombies h run away := by
    obtain ⟨k, t, j, times, path, lt, active, _, rfl⟩ := h.inside src run away
    exact (NulPos.physical src times path lt active).2.2.2
  sites h _ run away := by
    obtain ⟨k, t, j, times, path, lt, active, _, rfl⟩ := h.inside src run away
    exact builderSiteFacts active h.2.1.symm (NulPos.physical src times path lt active).1
  boundary h done_ := (h.notBack src _ done_).elim
  keepRun := by
    intro now y z idx u h _ run away go
    obtain ⟨k, t, j, times, path, lt, active, only, rfl⟩ := h.inside src run away
    obtain ⟨⟨p, rfl, outside⟩, state, _⟩ := h
    obtain ⟨_, _, invK, injK, pieceK, neV, neS⟩ := src.retimed times
    have fn := (NulPos.physical src times path lt active).1
    obtain ⟨t', step⟩ := nulNext pieceK invK rfl injK neV neS path lt
    obtain ⟨after_, alone⟩ := active.afterRun only step go
    have away' := builderRequestNone active state.symm fn
    obtain ⟨outside', state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    exact ⟨⟨p ++ [.run idx], by rw [List.append_assoc], outside'⟩, by rw [List.append_assoc]; exact state',
      k, t', j + 1, times, path.trans (.succ step (.zero _)), by omega, after_, alone⟩
  keepSchedule := by
    intro now y d u h _ run away go
    obtain ⟨k, t, j, times, path, lt, active, only, rfl⟩ := h.inside src run away
    obtain ⟨⟨p, rfl, outside⟩, state, _⟩ := h
    have fn := (NulPos.physical src times path lt active).1
    have away' := builderRequestNone active state.symm fn
    obtain ⟨outside', state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    exact ⟨⟨p ++ [.schedule d], by rw [List.append_assoc], outside'⟩, by rw [List.append_assoc]; exact state',
      k, u, j, times, path, by omega, active, only⟩
  keepTrigger := by
    intro now y z fl a u h _ run away go
    obtain ⟨k, t, j, times, path, lt, active, only, rfl⟩ := h.inside src run away
    obtain ⟨⟨p, rfl, outside⟩, state, _⟩ := h
    obtain ⟨kernel, _, _⟩ := src.retimed times
    have fn := (NulPos.physical src times path lt active).1
    have away' := builderRequestNone active state.symm fn
    obtain ⟨outside', state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    rcases active.agrees.trigger_every fl a with no | ⟨opened, st, dl, tm, found, kind, armed, go', _⟩
    · rw [go] at no; cases no
    rw [go'] at go
    cases go
    have same : y.machine.external.openFiles = k.openFiles := by rw [storedNul path active]
    have path' := expiredPath path (fun pre short => (nulInside (i := i) pre (by omega) kernel.filesApart).2.1) fl st dl tm
    have runs : Running (expiredState y fl st dl tm) l.tid (u.withStore (expiredKernel u.cursor.store fl st dl tm)) := by
      rw [active.relation.store]; exact active.running.expired ..
    exact ⟨⟨p ++ [.trigger fl a], by rw [List.append_assoc], outside'⟩, by rw [List.append_assoc]; exact state',
      _, _, j, times.appendExpiry tm (same ▸ found) kind armed, path', by omega,
      ⟨active.agrees.expired fl st dl tm, runs⟩, onlyTask_expiredKernel only fl st dl tm⟩
  decode := by
    intro now y z idx u h _ run away go
    obtain ⟨k, t, j, times, path, lt, active, _, rfl⟩ := h.inside src run away
    refine ⟨by simp [Composition.callAt], ?_⟩
    intro q member
    obtain rfl := List.mem_singleton.mp member
    exact builderDecoded active (NulPos.physical src times path lt active).1

private theorem nulWalk {l entry H₀ J tables i start x v}
    (src : NulSource l entry H₀ J tables i x v)
    (ex : (Ladder.trace P l.initial start).ending = .exhausted) (state : atPrefix l start = x.machine)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (nulThread v x.machine.external))
    (only : OnlyTask x.machine l.tid) {b : Nat}
    (next : ∀ {now y th}, NulPos l start x v now y → Agrees instrs.lifting y → Running y l.tid th →
      OnlyTask y.machine l.tid → Thread.pc image th = some (nulTarget i) →
      TokCont l entry now y.machine b) :
    TokCont l entry start x.machine (b + (7 + armedCount x.machine.external)) := by
  obtain ⟨kernel, _, inv0, inj0, piece0, neV0, neS0⟩ := src.retimed (.refl _)
  obtain ⟨w, walk, _⟩ := nulProgram piece0 inv0 rfl inj0 neV0 neS0
  have held : NulPos l start x v start x :=
    ⟨⟨[], by simp, OutsidePrefix.start ex⟩, state, x.machine.external, _, 0, .refl _, .zero _, by omega, ⟨ag, run⟩, only⟩
  have walk' := Walk.ofSteps walk (fun pre short => (nulInside (i := i) pre short kernel.filesApart).2.1)
  exact (nulSpan src start).indexedThen next _ ⟨_, _, held, ag, run, only, walk', nulNextPc i w _⟩ (Nat.le_refl _)

/-- Preserve `FileStateAt` across any `KeptBytes` memory update that leaves the
    `.data`/`.bss` segment (`[0x416fa0, 0x4181c0)`) and the tokenizer `FILE`
    allocation `(fp, allocationBytes)` untouched. Reusable by Stage 5 (`nulStore`)
    and Stages 1/2/4 (CALL push + `tables.cell` store). -/
theorem fileStateAt_of_kept {l J fp pos W} {s y : KernelState} {k : KernelData}
    (inv : HeapInv (heapEnv l) k J) (fr : KeptBytes k y.external W)
    (dataLoad : ∀ {p : Ptr} {bits : Nat},
      0x416fa0 ≤ p.toNat → p.toNat + bits / 8 ≤ 0x4181c0 →
      memLoad y.external p bits = memLoad k p bits)
    (fpKept : BytesKept k y.external [(fp, allocationBytes)])
    (pipes : PipeFrame l y)
    (file : FileStateAt l J {s with external := k} fp pos) :
    FileStateAt l J y fp pos := by
  obtain ⟨_, eqFr⟩ := fr.eq
  obtain ⟨_, ownFp, repFp, fdFp⟩ := file.stdio.heapFiles ⟨fp, .tokenizer⟩ List.mem_cons_self
  obtain ⟨unread, curK⟩ := file.cursor
  have repY : FileRep y.external fp .tokenizer :=
    repFp.ofFields fr.space (fun off bits fit =>
      FileHeap.fieldKept fpKept List.mem_cons_self (Nat.le_trans fit (by decide)))
  have curY : File.Cursor y.external fp l.ports.tokenizer Spec.Llama2c.tokBytes.toList pos unread :=
    curK.ofFileBytes repFp ownFp inv fpKept List.mem_cons_self (curK.kernel.kept fr)
  have pipesEq : y.external.pipes = k.pipes := by rw [eqFr]
  have pbEq (id : PipeId) : Llama2c.pipeBytes y id =
      Llama2c.pipeBytes {s with external := k} id := by
    simp only [Llama2c.pipeBytes, KernelData.pipe?, pipesEq]
  have staticRep {p : Ptr} {kind : Musl.Stdio.FileKind} (lo : 0x416fa0 ≤ p.toNat) (hi : p.toNat + Musl.Stdio.fileBytes ≤ 0x4181c0)
      (rep : FileRep k p kind) : FileRep y.external p kind :=
    rep.ofFieldsWithFlags fr.space
      (by unfold Musl.Stdio.field; rw [BitVec.add_zero, dataLoad lo (by unfold Musl.Stdio.fileBytes at hi; omega)]; simpa [Musl.Stdio.field] using rep.flags)
      (fun off bits bound => by
        unfold Musl.Stdio.field
        have posA := LinuxUserProofs.toNat_add_ofNat (a := p) (n := Musl.Stdio.fileBytes)
          (Nat.le_trans hi (by decide)) (i := off) (by omega)
        exact dataLoad (by rw [posA]; omega) (by rw [posA]; omega))
  have sInY : FileRep y.external stdin .stdin := staticRep (by decide) (by decide) file.stdio.staticIn
  have sOutY : FileRep y.external stdout .stdout := staticRep (by decide) (by decide) file.stdio.staticOut
  have sErrY : FileRep y.external stderr .stderr := staticRep (by decide) (by decide) file.stdio.staticErr
  refine ⟨⟨sInY, sOutY, sErrY, ?_, pipes,
      by unfold Musl.Stdio.field; exact (dataLoad (by decide) (by decide)).trans file.stdio.stderrLbf,
      ⟨fr.readable file.stdio.noThreads.1, (dataLoad (by decide) (by decide)).trans file.stdio.noThreads.2⟩,
      ⟨fr.readable file.stdio.needLocks.1, (dataLoad (by decide) (by decide)).trans file.stdio.needLocks.2⟩,
      ⟨fr.readable file.stdio.listLock.1, (dataLoad (by decide) (by decide)).trans file.stdio.listLock.2⟩,
      ⟨fr.readable file.stdio.listHead.1, fr.writable file.stdio.listHead.2⟩,
      ?_, file.stdio.distinct, file.stdio.kinds, file.stdio.two, ?_,
      fun f hf g hg ne => by
        obtain rfl := List.mem_singleton.mp hf; obtain rfl := List.mem_singleton.mp hg; exact (ne rfl).elim,
      fun f hf r hr => Apart.of_space' fr.space (file.stdio.staticApart f hf r hr),
      ?_, ?_⟩, ⟨unread, curY⟩, ?_⟩
  · intro pair hp
    obtain ⟨rd, eq⟩ := file.stdio.references pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨fr.readable rd, (dataLoad (by decide) (by decide)).trans eq⟩
  · obtain ⟨hd, prev, next⟩ := file.stdio.links
    exact ⟨(dataLoad (by decide) (by decide)).trans hd,
      (FileHeap.fieldKept fpKept List.mem_cons_self (by decide)).trans prev,
      (FileHeap.fieldKept fpKept List.mem_cons_self (by decide)).trans next⟩
  · intro f hf; obtain rfl := List.mem_singleton.mp hf
    exact ⟨.inr rfl, ownFp, repY, by rw [eqFr]; exact fdFp⟩
  · obtain ⟨n, buffered, bytes, eq⟩ := file.stdio.input
    have f8 : Musl.Stdio.field y.external stdin 8 64 = Musl.Stdio.field k stdin 8 64 := dataLoad (by decide) (by decide)
    have f16 : Musl.Stdio.field y.external stdin 16 64 = Musl.Stdio.field k stdin 16 64 := dataLoad (by decide) (by decide)
    refine ⟨n, buffered, ⟨by rw [f8, f16]; exact bytes.extent,
      fun ne => by rw [f8]; exact fr.readable (bytes.readable ne),
      fun idx hidx => by
        rw [f8]
        have rb := file.stdio.staticIn.readBounds
        rcases rb with ⟨p0, l0⟩ | ⟨loB, _, hiB⟩
        · have ex := bytes.extent; rw [p0, l0] at ex; omega
        · have ex := bytes.extent
          dsimp only at ex
          have hiBuf : (Musl.Stdio.field k stdin 8 64).toNat + buffered.length ≤ 0x417be8 := by
            have hhi : (Musl.Stdio.field k stdin 16 64).toNat ≤ 0x417be8 := hiB; omega
          have loBuf : 0x4177e8 ≤ (Musl.Stdio.field k stdin 8 64).toNat := loB
          have posA := LinuxUserProofs.toNat_add_ofNat (a := Musl.Stdio.field k stdin 8 64)
            (n := buffered.length) (by unfold Memory.userLimit; omega) hidx
          exact (dataLoad (by rw [posA]; omega) (by rw [posA]; omega)).trans (bytes.bytes idx hidx)⟩,
      by rw [pbEq]; exact eq⟩
  · change (Llama2c.pipeBytes y l.ports.sink).length +
      ((Musl.Stdio.field y.external stdout 40 64).toNat - (Musl.Stdio.field y.external stdout 56 64).toNat) +
      ((Musl.Stdio.field y.external stderr 40 64).toNat - (Musl.Stdio.field y.external stderr 56 64).toNat) ≤ _
    rw [pbEq,
      show Musl.Stdio.field y.external stdout 40 64 = Musl.Stdio.field k stdout 40 64 from dataLoad (by decide) (by decide),
      show Musl.Stdio.field y.external stdout 56 64 = Musl.Stdio.field k stdout 56 64 from dataLoad (by decide) (by decide),
      show Musl.Stdio.field y.external stderr 40 64 = Musl.Stdio.field k stderr 40 64 from dataLoad (by decide) (by decide),
      show Musl.Stdio.field y.external stderr 56 64 = Musl.Stdio.field k stderr 56 64 from dataLoad (by decide) (by decide)]
    exact file.stdio.budget
  · exact file.pristine.ofFields (pbEq _) (pbEq _)
      (by unfold Musl.Stdio.field; rw [dataLoad (by decide) (by decide), dataLoad (by decide) (by decide)]; exact file.pristine.empty)
      (fun f hf off ho => by
        unfold Musl.Stdio.field
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ho
        rcases hf with rfl | rfl <;> rcases ho with rfl | rfl <;> exact dataLoad (by decide) (by decide))

/-! ### Stage 5 theorem (`nulStoreStage`) -/

private theorem liveB19 : ∀ j ∈ ([4, 5, 12, 13, 22, 39, 53] : List Nat),
    (j, j) ∈ entryMap (Fn.build_tokenizer.live 19) := by decide +kernel

private theorem liveB12 : ∀ j ∈ ([3, 4, 5, 12, 13, 22, 39, 53] : List Nat),
    (j, j) ∈ entryMap (Fn.build_tokenizer.live 12) := by decide +kernel

private theorem liveB20 : ∀ j ∈ ([3, 4, 5, 12, 13, 22, 39, 53] : List Nat),
    (j, j) ∈ entryMap (Fn.build_tokenizer.live 20) := by decide +kernel

/-- Launch-uniform budget of Stage 5 (`nulStore`: block 19's 7 instructions). -/
noncomputable def nulStoreCost (l : Launch) : Nat :=
  7 + armedCount l.initial.external

set_option maxHeartbeats 4000000 in
/-- **Stage 5 (`nulStore`).** From `PiecePhase` at block 19 (`0x4044b5`), write
    the NUL byte at `finalByte`, advance `rbx`, branch to block 12 (`i + 1 < 32000`)
    or block 20 (`i + 1 = 32000`), and deliver `LoopHead (LoopFileState l entry H₀)`
    at index `i + 1`. -/
theorem nulStoreStage {l entry H₀ ds J x tables fp i v b}
    (cut : CutState l .tokenizer entry H₀)
    (phase : PiecePhase l entry H₀ ds J x tables fp i v)
    (next : ∀ {ds' J'}, LoopHead (LoopFileState l entry H₀) (TokFrame l entry H₀) l entry ds' (i + 1) J' fp →
      TokCont l entry ds' (atPrefix l ds') b) :
    TokCont l entry ds x.machine (b + nulStoreCost l) := by
  let s₀ := atPrefix l entry
  let S := reg s₀ .rsp
  let base := S + 8
  let root := base + 968
  let slot := cut.extra.1
  have src : NulSource l entry H₀ J tables i x v :=
    ⟨⟨ds, phase.frame⟩, phase.extra.physical.safe, phase.piece, phase.pieceNeVocab, phase.pieceNeScores⟩
  have act0 : AtThread l.tid x (nulThread v x.machine.external) := ⟨phase.agrees, phase.running⟩
  have xv (j : Nat) (hj : j < Reg.count) (m : j ∈ ([4, 5, 12, 13, 22, 39, 53] : List Nat)) :
      (argsOf (Machine.ThreadContext.capture x.machine))[j] = v[j] := by
    rw [argsOf_get, Reg.ofContext_capture]
    exact (act0.relation.boundary.at_knows j j (liveB19 j m)).2.symm
  have walked := nulWalk (entry := entry) src phase.exhausted phase.state phase.agrees phase.running phase.only (b := b)
    (fun {now y th} npos agY runY onlyY pcY => by
      obtain ⟨⟨p, rfl, outside⟩, stateY, k, t, j, times, path, le, activeY, onlyY'⟩ := npos
      obtain rfl := runningUnique runY activeY.running
      obtain ⟨kernelK, safeK, invK, injK, pieceK, neVocK, neScoK⟩ := src.retimed times
      rcases Nat.lt_or_ge j 7 with lt | ge
      · exact ((nulInside (i := i) path lt kernelK.filesApart).2.2.1 pcY).elim
      obtain rfl : j = 7 := by omega
      obtain ⟨w, rfl, bxW, keptW, recsY⟩ := nulEnd pieceK invK rfl injK neVocK neScoK path
      have storedY : y.machine.external = memStore k (Build.finalByte tables k i) (0 : BitVec 8) := by
        have h := activeY.relation.store.symm
        unfold nulNextThread at h; split at h <;> exact h
      -- Geometry of the single written byte `finalByte tables k i` inside `(tables.ptr k i, (piece i).length + 1) ∈ J.allocs`
      let ptr := tables.ptr k i
      let len := (Calls.Tokenizer.piece i).length
      have ownP : (ptr, len + 1) ∈ J.allocs := pieceK.owned
      obtain ⟨rdP, wrP⟩ := FileHeap.allocationAccess invK ownP
      have addrF : (Build.finalByte tables k i).toNat = ptr.toNat + len :=
        toNat_add_ofNat rdP.1 (Nat.lt_succ_self _)
      have subF : Within (Build.finalByte tables k i, 1) (ptr, len + 1) := by
        change ptr.toNat ≤ (Build.finalByte tables k i).toNat ∧ (Build.finalByte tables k i).toNat + 1 ≤ ptr.toNat + (len + 1)
        rw [addrF]; omega
      have wrF : Writable code k (Build.finalByte tables k i) 1 := by
        rw [← (phase.frame.timers phase.extra.physical.safe times).1.layout.codeEq]
        exact wrP.sub subF.1 subF.2
      have frNul : KeptBytes k y.machine.external [(Build.finalByte tables k i, 1)] :=
        storedY ▸ KeptBytes.store k (Build.finalByte tables k i) (0 : BitVec 8)
      obtain ⟨_, eqFr⟩ := frNul.eq
      obtain ⟨moved, _⟩ := phase.frame.timers phase.extra.physical.safe times
      have physG : AllocatorReplies.PhysicalFacts l {x.machine with external := k} :=
        PhysicalFacts.timers phase.extra.physical times
      -- Helper: any foreign range within userLimit is `Apart` from `finalByte`
      have apartForeign {q : Ptr} {n : Nat} (f : FileHeap.Foreign (heapEnv l) q n)
          (qLim : q.toNat + n ≤ Memory.userLimit) :
          Apart k q n (Build.finalByte tables k i) 1 :=
        injK.apart qLim (Nat.le_trans subF.2 rdP.1)
          (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ subF (alloc_foreign invK ownP f).symm)
      have loadForeign {q : Ptr} {bits : Nat} (f : FileHeap.Foreign (heapEnv l) q (bits / 8))
          (qLim : q.toNat + bits / 8 ≤ Memory.userLimit) :
          memLoad y.machine.external q bits = memLoad k q bits :=
        frNul.load qLim (fun w' hw' => List.mem_singleton.mp hw' ▸ apartForeign f qLim)
      have dataLoad {q : Ptr} {bits : Nat} (lo : 0x416fa0 ≤ q.toNat) (hi : q.toNat + bits / 8 ≤ 0x4181c0) :
          memLoad y.machine.external q bits = memLoad k q bits :=
        loadForeign (dataForeignAt (l := l) lo hi) (Nat.le_trans hi (by decide))
      have rodataForeignAt {q : Ptr} {n : Nat} (lo : 0x413000 ≤ q.toNat) (hi : q.toNat + n ≤ 0x415de8) :
          FileHeap.Foreign (heapEnv l) q n :=
        ⟨(0x413000, 0x2de8), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), lo, hi⟩
      -- Register values at `y.machine`
      have yw (j : Nat) (hj : j < Reg.count) (m : j ∈ ([3, 4, 5, 12, 13, 22, 39, 53] : List Nat)) :
          (argsOf (Machine.ThreadContext.capture y.machine))[j] = w[j] := by
        rw [argsOf_get, Reg.ofContext_capture]
        have hb := activeY.relation.boundary
        unfold nulNextThread at hb
        split at hb
        · exact (hb.at_knows j j (liveB20 j m)).2.symm
        · exact (hb.at_knows j j (liveB12 j m)).2.symm
      have yReg (r : X86.Syntax.Reg) (j : Nat) (hj : j < Reg.count)
          (eqR : Llama2c.word (argsOf (Machine.ThreadContext.capture y.machine)) j hj = reg y.machine r)
          (m : j ∈ ([4, 5, 12, 13, 22, 39, 53] : List Nat)) (keep : j ∉ ([0, 2, 3, 19] : List Nat)) :
          reg y.machine r = Llama2c.word v j hj := by
        rw [← eqR]; change Value.get 64 _ = Value.get 64 _
        rw [yw j hj (List.mem_cons_of_mem _ m), keptW.get j hj keep]
      have rspY : reg y.machine .rsp = S - 72 := by
        have e := yReg .rsp 4 (by decide) (argsOf_get64 _ 4 (by decide)) (by decide) (by decide)
        have old : reg x.machine .rsp = Llama2c.word v 4 := by
          exact (argsOf_get64 _ 4 (by decide)).symm.trans (congrArg (Value.get 64) (xv 4 (by decide) (by decide)))
        exact e.trans (old.symm.trans phase.frame.rsp)
      have rbpY : reg y.machine .rbp = base + 368 := by
        have e := yReg .rbp 5 (by decide) (argsOf_get64 _ 5 (by decide)) (by decide) (by decide)
        have old : reg x.machine .rbp = Llama2c.word v 5 := by
          exact (argsOf_get64 _ 5 (by decide)).symm.trans (congrArg (Value.get 64) (xv 5 (by decide) (by decide)))
        exact e.trans (old.symm.trans phase.frame.rbp)
      have rbxY : reg y.machine .rbx = BitVec.ofNat 64 (4 * (i + 1)) := by
        exact (argsOf_get64 _ 3 (by decide)).symm.trans ((congrArg (Value.get 64) (yw 3 (by decide) (by decide))).trans bxW)
      have r12Y : reg y.machine .r12 = fp :=
        (yReg .r12 12 (by decide) (argsOf_get64 _ 12 (by decide)) (by decide) (by decide)).trans phase.regs.file
      have r13Y : reg y.machine .r13 = 128000 :=
        (yReg .r13 13 (by decide) (argsOf_get64 _ 13 (by decide)) (by decide) (by decide)).trans phase.regs.limit
      have fsY : Llama2c.word (argsOf (Machine.ThreadContext.capture y.machine)) 53 = 0x418078 := by
        change Value.get 64 _ = 0x418078
        rw [yw 53 (by decide) (by decide), keptW.get 53 (by decide) (by decide)]
        exact phase.regs.fs
      have dfY : (argsOf (Machine.ThreadContext.capture y.machine))[22].get 1 = 0 := by
        rw [yw 22 (by decide) (by decide), keptW.get 22 (by decide) (by decide)]
        exact phase.regs.df
      have mxcsrY : mxcsrControlBits ((argsOf (Machine.ThreadContext.capture y.machine))[39].get 32) =
          mxcsrControlBits ((argsOf (Machine.ThreadContext.capture s₀))[39].get 32) := by
        rw [yw 39 (by decide) (by decide), keptW.get 39 (by decide) (by decide),
          ← xv 39 (by decide) (by decide), phase.extra.mxcsr]
      -- Heap safety and `BytesKept` for `frameKeep s₀`
      have tpF : FileHeap.Foreign (heapEnv l) 0x418078 8 := dataForeignAt (l := l) (by decide) (by decide)
      have safeNul : HeapSafe J 0x418078 (Build.finalByte tables k i, 1) :=
        allocSafe invK ownP subF
          (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ subF (alloc_foreign invK ownP tpF).symm)
          (Nat.le_trans subF.2 rdP.1)
      have heapY : Llama2c.Calls.HeapHere (heapEnv l) J 0x418078 (frameKeep s₀) y.machine.external root 32712 56 :=
        moved.heap.keptSafe (initOfAlloc invK ownP) frNul
          (fun w' hw' => List.mem_singleton.mp hw' ▸ safeNul)
      have frameKeepY : BytesKept k y.machine.external (frameKeep s₀) := by
        intro r hr idx hidx
        have rdR := moved.heap.keepMapped r hr
        have offR := moved.heap.keepOff r hr
        have pos := toNat_add_ofNat rdR.1 (i := idx) (by omega)
        have limR := rdR.1
        apply frNul.bytes _ (by rw [pos]; omega)
        intro w' hw'; obtain rfl := List.mem_singleton.mp hw'
        obtain ⟨reg_, regMem, _, loR, hiR⟩ := FileHeap.allocationRegion invK ownP
        have dj := offR.1 reg_ regMem
        apply injK.apart (by rw [pos]; omega) (Nat.le_trans subF.2 rdP.1)
        apply NumDisjoint.within ?_ ?_ dj
        · change r.1.toNat ≤ (r.1 + BitVec.ofNat 64 idx).toNat ∧
            (r.1 + BitVec.ofNat 64 idx).toNat + 1 ≤ r.1.toNat + max 1 r.2
          rw [pos]; omega
        · change reg_.base.toNat ≤ (Build.finalByte tables k i).toNat ∧
            (Build.finalByte tables k i).toNat + 1 ≤ reg_.base.toNat + reg_.len
          rw [addrF]; omega
      -- Stack window load preservation (`stackForeign`)
      have winLoad {kOff bits : Nat} (hk : kOff ≤ 32712) (hfit : bits / 8 ≤ kOff + 56) :
          memLoad y.machine.external (root - BitVec.ofNat 64 kOff) bits =
            memLoad k (root - BitVec.ofNat 64 kOff) bits := by
        have inW : InWindow root 32712 56 (root - BitVec.ofNat 64 kOff, bits / 8) := ⟨kOff, hk, hfit, rfl⟩
        have rd := moved.heap.window.readAt hk hfit
        have fW : FileHeap.Foreign (heapEnv l) (root - BitVec.ofNat 64 kOff) (bits / 8) := by
          obtain ⟨area, harea, loA, hiA⟩ := moved.layout.stackForeign
          have subW := Llama2c.Calls.HeapHere.within moved.heap.window inW
          exact ⟨area, harea, Nat.le_trans loA subW.1, Nat.le_trans subW.2 hiA⟩
        exact loadForeign fW rd.1
      have savedWord {d val : Nat} (small : d ≤ 48) (fits : val < 2 ^ 64)
          (old : Composition.Word {x.machine with external := k} (S - BitVec.ofNat 64 d) 8 val) :
          Composition.Word y.machine (S - BitVec.ofNat 64 d) 8 val := by
        have addr : S - BitVec.ofNat 64 d = root - BitVec.ofNat 64 (976 + d) := by
          dsimp [root, base]; rw [BitVec.ofNat_add]; bv_omega
        rw [addr] at old ⊢
        have read := moved.heap.window.readAt (k := 976 + d) (n := 8) (by omega) (by omega)
        have pos := moved.heap.window.at_ (k := 976 + d) (by omega)
        exact keepPhysicalWord fits read (frNul.readable read)
          (by rw [pos]; have := slot.top; omega) (winLoad (kOff := 976 + d) (bits := 64) (by omega) (by omega)) old
      -- Reentry at block 12 or block 20
      have pcNat := ripOfPc agY runY pcY
      have reY : Reentry y.machine := by
        unfold nulTarget at pcNat
        split at pcNat
        · exact LoopPC.b20.reentry agY runY pcNat
        · exact LoopPC.b12.reentry agY runY pcNat
      -- `PhysicalFacts` at `y.machine`
      have filesY : Files k y.machine.external :=
        storedY ▸ Files.store ⟨physG.apart, rfl, fun _ _ _ _ => rfl⟩ wrF
      have spaceG : Memory.space y.machine.external = Memory.space k := frNul.space
      have pagesG : y.machine.external.backing.nextPage = k.backing.nextPage := frNul.nextPage
      have physY : AllocatorReplies.PhysicalFacts l y.machine :=
        physG.backing (by rw [eqFr]) ⟨filesY.2.1, filesY.2.2⟩
          ⟨fun q hq => pagesG ▸ physG.space.allocated.files q (filesY.2.1 ▸ hq),
           fun a q off found => pagesG ▸ physG.space.allocated.mapped a q off (spaceG ▸ found)⟩
          filesY.1
      -- Ordinary travel gap from `ds` to `ds ++ p`
      have closedStart := phase.frame.outside cut.closed
      have gap0 := OrdinaryTravel.noReturn outside.noEntry closedStart.noCrossing
      have frameY : TokFrame l entry H₀ (ds ++ p) J y.machine 72 := by
        refine {
          rsp := rspY
          rbp := rbpY
          saved := fun save mem => savedWord (by revert mem save; decide) (BitVec.isLt _) (moved.saved save mem)
          ret := by
            have := savedWord (d := 0) (val := 0x401220) (by decide) (by decide) (by simpa using moved.ret)
            simpa using this
          fs := fsY
          df := dfY
          heap := heapY
          layout := moved.layout
          kept := fun r hr idx hidx => (frameKeepY r hr idx hidx).trans (moved.kept r hr idx hidx)
          built := moved.built.stored frameKeepY frNul
          fresh := moved.fresh
          row := moved.row.trans (List.prefix_append ds p)
          walk := .append (moved.walk.extendFinish (List.prefix_append ds p)) (outsideGap outside)
          kernel := kernelOnMain moved.kernel (by rw [eqFr]) frNul.nextPage
          reentry := reY
          shutdown := ⟨⟨frNul.readable moved.shutdown.fini.1, (dataLoad (by decide) (by decide)).trans moved.shutdown.fini.2⟩,
            ⟨frNul.readable moved.shutdown.weak.1, (dataLoad (by decide) (by decide)).trans moved.shutdown.weak.2⟩,
            ⟨frNul.readable moved.shutdown.lock.1, (dataLoad (by decide) (by decide)).trans moved.shutdown.lock.2⟩,
            frNul.readable moved.shutdown.tid, frNul.readable moved.shutdown.flag⟩
          tid := (dataLoad (by decide) (by decide)).trans moved.tid
          auxv := fun cold => (initOfAlloc invK ownP cold).elim
          beforeChat := moved.beforeChat.ofFields
            (dataLoad (by decide) (by decide)) (dataLoad (by decide) (by decide)) (dataLoad (by decide) (by decide)) }
      -- `FileStateAt` at `y.machine` (`fp ≠ ptr`!)
      have fileK : FileStateAt l J {x.machine with external := k} fp (Build.filePos (i + 1)) :=
        phase.file.timers times
      have fpKept : BytesKept k y.machine.external [(fp, allocationBytes)] := by
        intro r hr idx hidx
        obtain rfl := List.mem_singleton.mp hr
        obtain ⟨_, ownFp, _, _⟩ := fileK.stdio.heapFiles ⟨fp, .tokenizer⟩ List.mem_cons_self
        have rdFp := (FileHeap.allocationAccess invK ownFp).1
        have pos := toNat_add_ofNat rdFp.1 hidx
        have neFp : fp ≠ ptr := by
          have eqP : ptr = tables.ptr x.machine.external i := timersMemLoadEq times _ 64
          rw [eqP]; exact phase.pieceNeFp.symm
        have subFp : Within (fp + BitVec.ofNat 64 idx, 1) (fp, allocationBytes) := by
          unfold Within; dsimp only at pos ⊢; rw [pos]; omega
        have apFp : Apart k (fp + BitVec.ofNat 64 idx) 1 (Build.finalByte tables k i) 1 :=
          injK.apart (by rw [pos]; have := rdFp.1; omega) (Nat.le_trans subF.2 rdP.1)
            (NumDisjoint.within subFp subF (FileHeap.allocationApart invK ownFp ownP neFp))
        exact frNul.bytes _ (by rw [pos]; have := rdFp.1; omega) (fun w' hw' => List.mem_singleton.mp hw' ▸ apFp)
      have fileY : FileStateAt l J y.machine fp (Build.filePos (i + 1)) :=
        fileStateAt_of_kept invK frNul dataLoad fpKept physY.pipe fileK
      -- `LoopExtra` at `y.machine`
      have extraK := phase.extra.timers times
      have objLoad {off bits : Nat} (fit : off + bits / 8 ≤ 544) :
          memLoad y.machine.external (base + 368 + BitVec.ofNat 64 off) bits =
            memLoad k (base + 368 + BitVec.ofNat 64 off) bits := by
        have eqA : base + 368 + BitVec.ofNat 64 off = root - BitVec.ofNat 64 (600 - off) := by
          dsimp [root, base]
          have : (600 : Nat) = off + (600 - off) := by omega
          have h1 : (BitVec.ofNat 64 600 : BitVec 64) = BitVec.ofNat 64 off + BitVec.ofNat 64 (600 - off) := by
            rw [← BitVec.ofNat_add, ← this]
          bv_omega
        rw [eqA]
        exact winLoad (kOff := 600 - off) (bits := bits) (by omega) (by omega)
      have extraY : LoopExtra l entry H₀ (ds ++ p) J y.machine fp (i + 1) := by
        refine ⟨physY, extraK.amortized.travel gap0, by rw [frNul.space]; exact extraK.zero,
          extraK.fpNotEntry, ?_, ?_, ?_, mxcsrY, extraK.entryAllocs, ?_,
          ⟨frNul.readable extraK.gs.1, (dataLoad (by decide) (by decide)).trans extraK.gs.2⟩⟩
        · have e : memLoad y.machine.external (base + 368) 64 = memLoad k (base + 368) 64 := by
            simpa using objLoad (off := 0) (bits := 64) (by decide)
          simpa only [base, S, s₀, e] using extraK.vocabNotEntry
        · have e : memLoad y.machine.external (base + 368 + 8) 64 = memLoad k (base + 368 + 8) 64 :=
            objLoad (off := 8) (bits := 64) (by decide)
          simpa only [base, S, s₀, e] using extraK.scoresNotEntry
        · refine ⟨⟨fun q n lo hi => frNul.readable (extraK.stdioImage.1.access q n lo hi),
              fun q lo hi => by
                have b : memByte y.machine.external q = memByte k q :=
                  frNul.bytes q (Nat.le_trans hi (by decide)) (fun w' hw' => List.mem_singleton.mp hw' ▸
                    apartForeign (rodataForeignAt lo hi) (Nat.le_trans hi (by decide)))
                exact b.trans (extraK.stdioImage.1.byte q lo hi),
              heapY.window.injective⟩,
            (dataLoad (by decide) (by decide)).trans extraK.stdioImage.2.1,
            fun eof => by
              have eofK : (Musl.Stdio.field k Musl.Stdio.stdin 0 32 &&& 16) ≠ 0 := by
                unfold Musl.Stdio.field at eof ⊢; rwa [dataLoad (by decide) (by decide)] at eof
              have pipesEq : y.machine.external.pipes = k.pipes := by rw [eqFr]
              have pbEq : Llama2c.pipeBytes y.machine l.ports.source =
                  Llama2c.pipeBytes {x.machine with external := k} l.ports.source := by
                simp only [Llama2c.pipeBytes, KernelData.pipe?, pipesEq]
              rw [pbEq]; exact extraK.stdioImage.2.2 eofK⟩
        · intro r hr idx hidx
          have ownR : r ∈ J.allocs := extraK.entryAllocs r hr
          have rdR := (FileHeap.allocationAccess invK ownR).1
          have pos := toNat_add_ofNat rdR.1 hidx
          have neR : r.1 ≠ ptr := by
            intro eq
            have eqP : ptr = tables.ptr x.machine.external i := timersMemLoadEq times _ 64
            exact phase.pieceNotEntry r.2 (eqP ▸ eq ▸ hr)
          have subR : Within (r.1 + BitVec.ofNat 64 idx, 1) r := by unfold Within; dsimp only at pos ⊢; rw [pos]; omega
          have apR : Apart k (r.1 + BitVec.ofNat 64 idx) 1 (Build.finalByte tables k i) 1 :=
            injK.apart (by rw [pos]; have := rdR.1; omega) (Nat.le_trans subF.2 rdP.1)
              (NumDisjoint.within subR subF (FileHeap.allocationApart invK ownR ownP neR))
          exact (frNul.bytes _ (by rw [pos]; have := rdR.1; omega) (fun w' hw' => List.mem_singleton.mp hw' ▸ apR)).trans
            (extraK.entryBytes r hr idx hidx)
      -- `Build.Object` at `y.machine`
      have objK : Build.Object k (base + 368) tables := by
        have ld := fun p bits => timersMemLoadEq times p bits
        exact ⟨readableTimers phase.objectWords.read times,
          (ld _ _).trans phase.objectWords.vocab, (ld _ _).trans phase.objectWords.scores,
          (ld _ _).trans phase.objectWords.sorted, (ld _ _).trans phase.objectWords.count,
          (ld _ _).trans phase.objectWords.maximum,
          fun c => ⟨(ld _ _).trans (phase.objectWords.byte c).1, (ld _ _).trans (phase.objectWords.byte c).2⟩⟩
      have objY : Build.Object y.machine.external (base + 368) tables := by
        refine ⟨frNul.readable objK.read,
          by simpa using (objLoad (off := 0) (bits := 64) (by decide)).trans (by simpa using objK.vocab),
          (objLoad (off := 8) (bits := 64) (by decide)).trans objK.scores,
          (objLoad (off := 16) (bits := 64) (by decide)).trans objK.sorted,
          (objLoad (off := 24) (bits := 32) (by decide)).trans objK.count,
          (objLoad (off := 28) (bits := 32) (by decide)).trans objK.maximum,
          fun c => ?_⟩
        have hc : 2 * c.toNat + 32 + 1 < 544 := by have := c.toNat_lt; omega
        have e1 : base + 368 + BitVec.ofNat 64 (2 * c.toNat) + 32 =
            base + 368 + BitVec.ofNat 64 (2 * c.toNat + 32) := by rw [BitVec.ofNat_add]; bv_omega
        have e2 : base + 368 + BitVec.ofNat 64 (2 * c.toNat) + 32 + 1 =
            base + 368 + BitVec.ofNat 64 (2 * c.toNat + 33) := by rw [BitVec.ofNat_add]; bv_omega
        exact ⟨by rw [e1]; exact (objLoad (off := 2 * c.toNat + 32) (bits := 8) (by omega)).trans (by rw [← e1]; exact (objK.byte c).1),
          by rw [e2]; exact (objLoad (off := 2 * c.toNat + 33) (bits := 8) (by omega)).trans (by rw [← e2]; exact (objK.byte c).2)⟩
      -- `separate` for `i + 1`
      obtain ⟨awayP, cellAp, _⟩ := pieceReadApart pieceK invK injK neVocK neScoK
      have sepY : ∀ j < 26,
          let q := transformerField y.machine.external (S + 8 + 80) j
          q ≠ 0 → q ≠ tables.vocab ∧ q ≠ tables.scores ∧ ∀ k' < i + 1, q ≠ tables.ptr y.machine.external k' := by
        intro j hj
        have tfY : transformerField y.machine.external (S + 8 + 80) j =
            transformerField x.machine.external (S + 8 + 80) j :=
          (transformerFieldKept frameKeepY hj).trans (timersMemLoadEq times _ 64)
        simp only [tfY]
        intro nz
        obtain ⟨nv, ns, prev⟩ := phase.separate j hj nz
        refine ⟨nv, ns, fun k' hk' => ?_⟩
        have rdV := (FileHeap.allocationAccess invK pieceK.prior.vocab).1
        have cellRd (m : Nat) (hm : m < 32000) : Readable k (tables.cell m) 8 := by
          have pos := toNat_add_ofNat rdV.1 (i := 8 * m) (by omega)
          exact rdV.sub (by unfold Tables.cell; rw [pos]; omega) (by unfold Tables.cell; rw [pos]; omega)
        have bound := phase.inside
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk') with lt' | eq

        · have ptrEq : tables.ptr y.machine.external k' = tables.ptr x.machine.external k' := by
            unfold Llama2c.BuildTokenizer.Tables.ptr
            exact (frNul.load (cellRd k' (by omega)).1 (fun w' hw' => awayP.pointer k' lt' w' hw')).trans
              (timersMemLoadEq times _ 64)
          rw [ptrEq]; exact prev k' lt'
        · subst k'
          have ptrEq : tables.ptr y.machine.external i = tables.ptr x.machine.external i := by
            unfold Llama2c.BuildTokenizer.Tables.ptr
            exact (frNul.load (cellRd i phase.inside).1 (fun w' hw' => List.mem_singleton.mp hw' ▸ cellAp)).trans
              (timersMemLoadEq times _ 64)
          rw [ptrEq]; exact phase.pieceSeparate j hj
      -- `AtPC` at `y.machine` matching `if i + 1 < 32000 then 0x404440 else 0x4044d3`
      have targetEq : nulTarget i = (if i + 1 < 32000 then 0x404440 else 0x4044d3) := by
        unfold nulTarget
        have hi := phase.inside
        split <;> split <;> first | rfl | omega
      have atPcY : AtPC l y.machine (if i + 1 < 32000 then 0x404440 else 0x4044d3) :=
        ⟨⟨ds ++ p, outside.exhausted, stateY⟩, runY.current, runY.user, pcNat.trans targetEq⟩
      have headY : LoopHead (LoopFileState l entry H₀) (TokFrame l entry H₀) l entry (ds ++ p) (i + 1) J fp := {
        exhausted := outside.exhausted
        pc := stateY.symm ▸ atPcY
        index := by have := phase.inside; omega
        stack := S
        object := base + 368
        stackAtEntry := rfl
        objectAtEntry := rfl
        registers := stateY.symm ▸ ⟨rspY, rbxY, r12Y, r13Y, rbpY⟩
        firstLimit := fun h => by omega
        frame := stateY.symm ▸ frameY
        heap := heapOnMain phase.heap gap0 (by rw [stateY]; exact heapY.inv)
        account := phase.account
        pieceReceipts := extraY.amortized.pieceReceipts (by have := phase.inside; omega)
        tables := tables
        tableAlloc := ⟨.inr recsY.vocab, .inr recsY.scores⟩
        records := .inr (by rw [stateY, storedY]; exact recsY)
        separate := stateY.symm ▸ sepY
        objectWords := stateY.symm ▸ objY
        file := ⟨stateY.symm ▸ fileY, stateY.symm ▸ extraY⟩
        pipe := phase.pipe }
      exact stateY ▸ next (ds' := ds ++ p) (J' := J) headY)
  exact indexedToCutWeaken walked (by have := phase.frame.kernel.armedBound; unfold nulStoreCost; omega)

end ProvableZdr.Llama2c.BuildTokenizer.Machine
