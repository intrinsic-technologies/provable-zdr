import ProvableZdr.Llama2c.BuildTokenizer.Machine.LoopExtra
import ProvableZdr.Llama2c.BuildTokenizer.Machine.LoopReadSeam
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TokFaultExit
import ProvableZdr.Llama2c.BuildTokenizer.Machine.PieceMallocStage
import ProvableZdr.Llama2c.BuildTokenizer.Machine.NulStoreStage
import ProvableZdr.Llama2c.BuildTokenizer.Machine.HeaderRead
import ProvableZdr.Llama2c.BuildTokenizer.Machine.ShortReadExit
import ProvableZdr.Llama2c.BuildTokenizer.FileWord
import ProvableZdr.Mallocng.Free.Null

/-! Stages 1, 2, and 4 of the tokenizer record loop (`scoreRead`, `lengthRead`,
    and `pieceRead`) over a clean, spec-independent `LoopReadSeam`:
    - **Stage 1 (`scoreReadStage`):** `LoopHead i` (block 12, `0x404440`) →
      `readWalk .score` → `tables.scores = 0` (`nullRead`) or `tables.scores ≠ 0`
      (`regularRead` → `guardWalk .score` → block 22 `ShortReadExit` or block 14
      `ScorePhase`);
    - **Stage 2 (`lengthReadStage`):** `ScorePhase` (block 14, `0x404463`) →
      `readWalk .length` → `regularRead` into stack scratch `S - 60` →
      `guardWalk .length` → block 22 `ShortReadExit` or block 16 `LengthPhase`;
    - **Stage 4 (`pieceReadStage`):** `MallocPhase` (block 17, `0x404499`) →
      `tables.vocab = 0` (`tableFaultWalk` at `0x4044a4`), or `readWalk .piece`
      (writing `piecePtr` to `tables.cell i` + pushing `0x4044af`) →
      `piecePtr = 0` (`nullRead`) or `piecePtr ≠ 0` (`regularRead` →
      `guardWalk .piece` → block 22 `ShortReadExit` or block 19 `PiecePhase`). -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Llama2c.Main.Cleanup
open Mallocng ScratchDepth.Interior Musl.Stdio Img Llama2c.Calls Llama2c.MapWeights
open Prelude.Execution.CallingConvention (mxcsrControlBits)
open Composition.CallLegs.LocalExpiry

set_option maxRecDepth 16000

/-! ### Common heap & frozen-tokenizer helpers -/

/-- Two live allocations of positive distinct sizes have distinct base pointers. -/
theorem allocNeOfSizeNe {E m H p q n k} (inv : HeapInv E m H)
    (own1 : (p, n) ∈ H.allocs) (own2 : (q, k) ∈ H.allocs)
    (hn : 0 < n) (hk : 0 < k) (ne : n ≠ k) : p ≠ q := by
  have dj : NumDisjoint (p, n) (q, k) :=
    Build.apartMembers (Calloc.allocs_disjoint inv) own1 own2 (fun eq => ne (congrArg Prod.snd eq))
  intro eq; subst eq
  rcases dj with l1 | r1 <;> dsimp only at * <;> omega

private theorem rodataForeign {l : Launch} {q : Ptr} {n : Nat}
    (lo : 0x413000 ≤ q.toNat) (hi : q.toNat + n ≤ 0x415de8) :
    FileHeap.Foreign (heapEnv l) q n :=
  ⟨(0x413000, 0x2de8), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), lo, hi⟩

private theorem dataForeign {l : Launch} {q : Ptr} {n : Nat}
    (lo : 0x416fa0 ≤ q.toNat) (hi : q.toNat + n ≤ 0x4181c0) :
    FileHeap.Foreign (heapEnv l) q n :=
  ⟨(0x416fa0, 0x1220), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))), lo, hi⟩

private theorem pieceByteOfTok {i t : Nat} (hi : i < 32000) (ht : t < Build.bytesAt i) :
    (Spec.Llama2c.tokBytes.toList.getD (Build.filePos i + 8 + t) 0) =
      (Calls.Tokenizer.piece i)[t]'(by rw [(Build.recordBytes hi).2.2.1]; exact ht) := by
  have valid := Calls.Tokenizer.Frozen.entries.atCursor hi
  have fits : Build.filePos i + 8 + Build.bytesAt i ≤ Spec.Llama2c.tokBytes.size := valid.fits
  have ltTok : Build.filePos i + 8 + t < Spec.Llama2c.tokBytes.size := by omega
  have lhs : Spec.Llama2c.tokBytes.toList.getD (Build.filePos i + 8 + t) 0 =
      Spec.Llama2c.tokBytes.getD (Build.filePos i + 8 + t) := by
    simp only [List.getD, Prelude.Bytes.Chunked.toList, Prelude.Bytes.Chunked.toListFrom,
      List.getElem?_map, List.getElem?_range' ltTok, Option.map_some, Option.getD_some, Nat.zero_add, Nat.one_mul]
  have rhs : (Calls.Tokenizer.piece i)[t]'(by rw [(Build.recordBytes hi).2.2.1]; exact ht) =
      Spec.Llama2c.tokBytes.getD (Build.filePos i + 8 + t) := by
    simp only [Calls.Tokenizer.piece, Calls.Tokenizer.pieceAt, Build.filePos,
      Prelude.Bytes.Chunked.toListFrom, List.getElem_map, List.getElem_range', Nat.one_mul]
  rw [lhs, rhs]

/-! ### Phase data structure between Stage 1 and Stage 2 (`ScorePhase`) -/

/-- State at block 14 (`0x404463`) after a successful 4-byte score `fread`
    for record `i < 32000`. Ready for Stage 2 (`lengthReadStage`). -/
structure ScorePhase (l : Launch) (entry : List Decision) (H₀ : HeapState)
    (ds : List Decision) (J : HeapState) (x : State image)
    (tables : Llama2c.BuildTokenizer.Tables) (fp : Ptr) (i : Nat) (v : Regs) : Prop where
  inside : i < 32000
  exhausted : (Ladder.trace P l.initial ds).ending = .exhausted
  state : atPrefix l ds = x.machine
  agrees : Agrees instrs.lifting x
  running : Running x l.tid (Build.block 14 Fn.build_tokenizer.b14 v x.machine.external entryStack)
  only : OnlyTask x.machine l.tid
  regs : Build.RecordRegs (mainCaller (atPrefix l entry)) i fp 0x418078 v
  frame : TokFrame l entry H₀ ds J x.machine 72
  heap : HeapAt l ds J
  account : PieceAccount l J i
  file : FileStateAt l J x.machine fp (Build.filePos i + 4)
  extra : LoopExtra l entry H₀ ds J x.machine fp i
  tableAlloc : (tables.vocab = 0 ∨ (tables.vocab, 256000) ∈ J.allocs) ∧
    (tables.scores, 128000) ∈ J.allocs
  records : i = 0 ∨ Llama2c.BuildTokenizer.Records tables J x.machine.external i
  separate : ∀ j < 26,
    let p := transformerField x.machine.external (reg (atPrefix l entry) .rsp + 8 + 80) j
    p ≠ 0 → p ≠ tables.vocab ∧ p ≠ tables.scores ∧ ∀ k < i, p ≠ tables.ptr x.machine.external k
  objectWords : Build.Object x.machine.external (reg (atPrefix l entry) .rsp + 8 + 368) tables
  score : memLoad x.machine.external (tables.score i) 32 = Build.scoreAt i
  pipe : PipeDevice l

/-! ### Shared post-`fread` guard walk (`afterRegularRead`) & `LoopExtra` transport -/

private theorem liveLoopGuard (f : Build.Field) (hf : f = .score ∨ f = .length ∨ f = .piece) :
    ∀ j ∈ ([3, 4, 5, 12, 13, 22, 39, 53] : List Nat),
      (j, j) ∈ entryMap (Fn.build_tokenizer.live (f.label + 1)) := by
  rcases hf with rfl | rfl | rfl <;> decide +kernel

private theorem liveLoopSuccess (f : Build.Field) (hf : f = .score ∨ f = .length ∨ f = .piece) :
    ∀ j ∈ ([3, 4, 5, 12, 13, 22, 39, 53] : List Nat),
      (j, j) ∈ entryMap (Fn.build_tokenizer.live (f.label + 2)) := by
  rcases hf with rfl | rfl | rfl <;> decide +kernel

private theorem liveLoopShort : ∀ j ∈ ([4, 5, 22, 53] : List Nat),
    (j, j) ∈ entryMap (Fn.build_tokenizer.live 22) := by decide +kernel

private theorem liveB12Reg : ∀ j ∈ ([3, 4, 5, 12, 13, 22, 39, 53] : List Nat),
    (j, j) ∈ entryMap (Fn.build_tokenizer.live 12) := by decide +kernel

private theorem liveB14Reg : ∀ j ∈ ([3, 4, 5, 12, 13, 22, 39, 53] : List Nat),
    (j, j) ∈ entryMap (Fn.build_tokenizer.live 14) := by decide +kernel

private theorem liveB17Reg : ∀ j ∈ ([0, 3, 4, 5, 12, 13, 14, 15, 22, 39, 53] : List Nat),
    (j, j) ∈ entryMap (Fn.build_tokenizer.live 17) := by decide +kernel

private theorem blockValReg {label : Nat} {body} {y : State image} {tid v m}
    (active : AtThread tid y (Build.block label body v m entryStack)) (i : Nat) (hi : i < Reg.count)
    (live : (i, i) ∈ instrs.knows (Build.block label body v m entryStack)) :
    (argsOf (Machine.ThreadContext.capture y.machine))[i] = v[i] := by
  rw [argsOf_get, Reg.ofContext_capture]
  exact (active.relation.boundary.at_knows i i live).2.symm

private theorem guardReentryOfField {l : Launch} (f : Build.Field) (hf : f = .score ∨ f = .length ∨ f = .piece)
    {y : State image} {v m} (ag : Agrees instrs.lifting y)
    (run : Running y l.tid (guardThread f v m)) : Reentry y.machine := by
  rcases hf with rfl | rfl | rfl
  · have pc : Thread.pc image (guardThread .score v m) = some 0x404459 := by
      rw [builderPc rfl]; change some (place_build_tokenizer.pc _ (Fn.build_tokenizer.fn.code.firsts.get 13 + 0)) = _; decide +kernel
    exact LoopPC.b13.reentry ag run (ripOfPc ag run pc)
  · have pc : Thread.pc image (guardThread .length v m) = some 0x40447a := by
      rw [builderPc rfl]; change some (place_build_tokenizer.pc _ (Fn.build_tokenizer.fn.code.firsts.get 15 + 0)) = _; decide +kernel
    exact LoopPC.b15.reentry ag run (ripOfPc ag run pc)
  · have pc : Thread.pc image (guardThread .piece v m) = some 0x4044af := by
      rw [builderPc rfl]; change some (place_build_tokenizer.pc _ (Fn.build_tokenizer.fn.code.firsts.get 18 + 0)) = _; decide +kernel
    exact LoopPC.b18.reentry ag run (ripOfPc ag run pc)

private theorem successReentryOfField {l : Launch} (f : Build.Field) (hf : f = .score ∨ f = .length ∨ f = .piece)
    {z : State image} {w m} (ag : Agrees instrs.lifting z)
    (run : Running z l.tid (Build.block (f.label + 2) f.successBody w m entryStack)) : Reentry z.machine := by
  rcases hf with rfl | rfl | rfl
  · have pc : Thread.pc image (Build.block 14 Fn.build_tokenizer.b14 w m entryStack) = some 0x404463 := by
      rw [builderPc rfl]; change some (place_build_tokenizer.pc _ (Fn.build_tokenizer.fn.code.firsts.get 14 + 0)) = _; decide +kernel
    exact LoopPC.b14.reentry ag run (ripOfPc ag run pc)
  · have pc : Thread.pc image (Build.block 16 Fn.build_tokenizer.b16 w m entryStack) = some 0x404480 := by
      rw [builderPc rfl]; change some (place_build_tokenizer.pc _ (Fn.build_tokenizer.fn.code.firsts.get 16 + 0)) = _; decide +kernel
    exact LoopPC.b16.reentry ag run (ripOfPc ag run pc)
  · have pc : Thread.pc image (Build.block 19 Fn.build_tokenizer.b19 w m entryStack) = some 0x4044b5 := by
      rw [builderPc rfl]; change some (place_build_tokenizer.pc _ (Fn.build_tokenizer.fn.code.firsts.get 19 + 0)) = _; decide +kernel
    exact LoopPC.b19.reentry ag run (ripOfPc ag run pc)

/-- Output delivered by `afterRegularRead` when the guard block sees `rax = 1`
    and lands at the field's success block (`b14`, `b16`, or `b19`). -/
private structure AfterGuardOk (l : Launch) (entry : List Decision) (H₀ : HeapState)
    (f : Build.Field) (dsY : List Decision) (J : HeapState)
    (y : State image) (v : Regs) (k : KernelData) (fp : Ptr) (pos i iAmort : Nat)
    (dsZ : List Decision) (z : State image) (w2 : Regs) : Prop where
  exhausted : (Ladder.trace P l.initial dsZ).ending = .exhausted
  state : atPrefix l dsZ = z.machine
  agrees : Agrees instrs.lifting z
  running : Running z l.tid (Build.block (f.label + 2) f.successBody w2 z.machine.external entryStack)
  only : OnlyTask z.machine l.tid
  regs : Build.RecordRegs (mainCaller (atPrefix l entry)) i fp 0x418078 w2
  frame : TokFrame l entry H₀ dsZ J z.machine 72
  heap : HeapAt l dsZ J
  physical : AllocatorReplies.PhysicalFacts l z.machine
  file : FileStateAt l J z.machine fp (pos + (f.size v).toNat)
  amortized : AmortizedReceipts l dsZ iAmort
  mxcsr : mxcsrControlBits ((argsOf (Machine.ThreadContext.capture z.machine))[39].get 32) =
    mxcsrControlBits ((argsOf (Machine.ThreadContext.capture (atPrefix l entry)))[39].get 32)
  space : Memory.space z.machine.external = Memory.space y.machine.external
  pipes : z.machine.external.pipes = y.machine.external.pipes
  keptByte : ∀ (p : Ptr), p.toNat < Memory.userLimit →
    Apart y.machine.external p 1 (f.dst v k) (f.size v).toNat →
    Apart y.machine.external p 1 fp allocationBytes →
    Apart y.machine.external p 1 0x4180ac 4 →
    ((reg (atPrefix l entry) .rsp - 80).toNat ≤ p.toNat ∨
      p.toNat < (reg (atPrefix l entry) .rsp + 8 + 968).toNat - 32712) →
    memByte z.machine.external p = memByte y.machine.external p
  fullBytes : ∀ t < (f.size v).toNat,
    memLoad z.machine.external (f.dst v k + BitVec.ofNat 64 t) 8 =
      (Spec.Llama2c.tokBytes.toList.getD (pos + t) 0).toBitVec

set_option maxHeartbeats 2000000 in
/-- Shared guard walk (`b13`, `b15`, or `b18`) after any regular loop `fread`.
    Routes `rax = 0` to `shortReadExitOfCut` (`ShortReadExit`) at block 22 and
    `rax = 1` to `next` with complete `AfterGuardOk` facts. -/
private theorem afterRegularRead {l entry H₀ f dsY J y v w k fp pos i iAmort ds1 y1 out b}
    (hf : f = .score ∨ f = .length ∨ f = .piece)
    (cut : CutState l .tokenizer entry H₀)
    (init : J.ctx.initDone ≠ 0)
    (regsV : Build.RecordRegs (mainCaller (atPrefix l entry)) i fp 0x418078 v)
    (v39 : mxcsrControlBits (v[39].get 32) =
      mxcsrControlBits ((argsOf (Machine.ThreadContext.capture (atPrefix l entry)))[39].get 32))
    (frame80 : TokFrame l entry H₀ dsY J y.machine 80) (heapY : HeapAt l dsY J)
    (fileY : FileStateAt l J y.machine fp pos)
    (dstAbove : (∃ a n, (a, n) ∈ J.allocs ∧ Within (f.dst v k, (f.size v).toNat) (a, n)) ∨
      (f.dst v k = reg (atPrefix l entry) .rsp - 60 ∧ (f.size v).toNat = 4))
    (amortY : AmortizedReceipts l dsY iAmort)
    (args : Build.ReadArgs f v w k)
    (post : LoopRegularPost l entry H₀ f dsY J y v w k fp pos ds1 y1 out)
    (next : ∀ {dsZ z w2},
      AfterGuardOk l entry H₀ f dsY J y v k fp pos i iAmort dsZ z w2 →
      TokCont l entry dsZ z.machine b) :
    TokCont l entry ds1 y1.machine
      (b + (shortReadBudget + armedCount l.initial.external) + (2 + armedCount l.initial.external)) := by
  let s₀ := atPrefix l entry
  let S := reg s₀ .rsp
  obtain ⟨suffix, hsuffix⟩ := post.walk.prefix
  subst ds1
  let ds1 := dsY ++ suffix
  have act1 : AtThread l.tid y1 (guardThread f out.values y1.machine.external) := ⟨post.agrees, post.running⟩
  have r1 (j : Nat) (hj : j < Reg.count) (m : j ∈ ([3, 4, 5, 12, 13, 22, 39, 53] : List Nat)) :
      (argsOf (Machine.ThreadContext.capture y1.machine))[j] = out.values[j] :=
    blockValReg act1 j hj (by
      rcases hf with rfl | rfl | rfl
      · exact liveLoopGuard .score (.inl rfl) j m
      · exact liveLoopGuard .length (.inr (.inl rfl)) j m
      · exact liveLoopGuard .piece (.inr (.inr rfl)) j m)
  have v4 : Llama2c.word v 4 = S - 72 := by
    have := regsV.stack; rw [mainCaller_rsp] at this; dsimp only [S, s₀]; bv_omega
  have v5 : Llama2c.word v 5 = S + 8 + 368 := by
    have := regsV.object; rw [mainCaller_rsp] at this; dsimp only [S, s₀]; bv_omega
  have rsp1 : reg y1.machine .rsp = S - BitVec.ofNat 64 72 := by
    have e := (argsOf_get64 _ 4 (by decide)).symm.trans (congrArg (Value.get 64) (r1 4 (by decide) (by decide)))
    change reg y1.machine .rsp = Llama2c.word out.values 4 at e
    rw [e, post.rsp, args.stack]; change Llama2c.word v 4 - 8 + 8 = _; rw [v4]; bv_omega
  have rbp1 : reg y1.machine .rbp = S + 8 + 368 := by
    have e := (argsOf_get64 _ 5 (by decide)).symm.trans (congrArg (Value.get 64) (r1 5 (by decide) (by decide)))
    change reg y1.machine .rbp = Llama2c.word out.values 5 at e
    rw [e, post.saved.2.1]
    exact (congrArg (Value.get 64) args.bp).trans v5
  have fs1 : Llama2c.word (argsOf (Machine.ThreadContext.capture y1.machine)) 53 = 0x418078 := by
    change Value.get 64 _ = _
    rw [r1 53 (by decide) (by decide)]
    have s53 := congrArg Prod.fst post.saved.2.2.2.2.2.2
    simp only [savedControls] at s53
    rw [s53]
    have c := congrArg Prod.fst args.controls
    simp only [savedControls] at c
    rw [c]; exact regsV.fs
  have df1 : (argsOf (Machine.ThreadContext.capture y1.machine))[22].get 1 = 0 := by
    rw [r1 22 (by decide) (by decide)]; exact post.df
  have re1 : Reentry y1.machine := guardReentryOfField f hf post.agrees post.running
  have frame1 : TokFrame l entry H₀ ds1 J y1.machine 72 :=
    (TokFrame.ofMem frame80 post.mem rsp1 rbp1 fs1 df1 post.kernel re1 init).travel post.walk
  have closedC := frame80.outside cut.closed
  have gap1 := OrdinaryTravel.noReturn post.noEntry closedC.noCrossing
  have heap1 : HeapAt l ds1 J :=
    heapOnMain heapY gap1 (by rw [post.state]; exact frame1.heap.inv)
  have amort1 : AmortizedReceipts l ds1 iAmort := amortY.travel gap1
  have src1 : GuardSource l y1 := ⟨post.kernel, post.physical⟩
  have walked := guardWalk (f := f) (entry := entry) src1 post.exhausted post.state post.agrees post.running post.only
    (b := b + (shortReadBudget + armedCount l.initial.external))
    (fun {now z th} gpos ag2 run2 only2 pc2 => by
      obtain ⟨q, k2, w2, rfl, outside2, state2, times2, kept2, storeZ, rfl, active2, onlyZ⟩ :=
        gpos.atTarget src1 run2 pc2
      obtain ⟨frameG, _⟩ := frame1.timers post.physical.safe times2
      have physZ := physicalSameStore (PhysicalFacts.timers post.physical times2) (s' := z.machine) storeZ
      have keptR (j : Nat) (hj : j < Reg.count) (m : j ∈ ([4, 5, 22, 53] : List Nat))
          (zv : (argsOf (Machine.ThreadContext.capture z.machine))[j] = w2[j]) :
          (argsOf (Machine.ThreadContext.capture z.machine))[j] =
            (argsOf (Machine.ThreadContext.capture y1.machine))[j] := by
        rw [zv, kept2.get j hj (by intro h19; simp at m h19; omega), r1 j hj (by simp at m ⊢; omega)]
      have closedR := frame1.outside cut.closed
      have gapZ := OrdinaryTravel.noReturn outside2.noEntry closedR.noCrossing
      have assemble (zv : ∀ j (hj : j < Reg.count), j ∈ ([4, 5, 22, 53] : List Nat) →
          (argsOf (Machine.ThreadContext.capture z.machine))[j] = w2[j]) (reZ : Reentry z.machine) :
          TokFrame l entry H₀ (ds1 ++ q) J z.machine 72 ∧ HeapAt l (ds1 ++ q) J := by
        have k4 := keptR 4 (by decide) (by decide) (zv 4 (by decide) (by decide))
        have k5 := keptR 5 (by decide) (by decide) (zv 5 (by decide) (by decide))
        have k22 := keptR 22 (by decide) (by decide) (zv 22 (by decide) (by decide))
        have k53 := keptR 53 (by decide) (by decide) (zv 53 (by decide) (by decide))
        have frameZ := (frameG.reframe (s' := z.machine) storeZ
          ((argsOf_get64 _ 4 (by decide)).symm.trans ((congrArg (Value.get 64) k4).trans (argsOf_get64 _ 4 (by decide))))
          ((argsOf_get64 _ 5 (by decide)).symm.trans ((congrArg (Value.get 64) k5).trans (argsOf_get64 _ 5 (by decide))))
          (congrArg (Value.get 64) k53) (congrArg (Value.get 1) k22) reZ).travel (outsideGap outside2)
        exact ⟨frameZ, heapOnMain heap1 gapZ (by rw [state2]; exact frameZ.heap.inv)⟩
      by_cases one : Llama2c.word out.values 0 = 1
      · have thread : guardNextThread f out.values w2 k2 =
            Build.block (f.label + 2) f.successBody w2 k2 entryStack := by
          unfold guardNextThread; simp only [one, ↓reduceIte]
        rw [thread] at active2
        have zv (j : Nat) (hj : j < Reg.count) (m : j ∈ ([3, 4, 5, 12, 13, 22, 39, 53] : List Nat)) :
            (argsOf (Machine.ThreadContext.capture z.machine))[j] = w2[j] :=
          blockValReg active2 j hj (by
            rcases hf with rfl | rfl | rfl
            · exact liveLoopSuccess .score (.inl rfl) j m
            · exact liveLoopSuccess .length (.inr (.inl rfl)) j m
            · exact liveLoopSuccess .piece (.inr (.inr rfl)) j m)
        have runZ : Running z l.tid (Build.block (f.label + 2) f.successBody w2 z.machine.external entryStack) := by
          rw [storeZ]; exact active2.running
        have reZ : Reentry z.machine := successReentryOfField f hf ag2 runZ
        obtain ⟨frameZ, heapZ⟩ := assemble (fun j hj m => zv j hj (by simp at m ⊢; omega)) reZ
        have regsZ : Build.RecordRegs (mainCaller s₀) i fp 0x418078 w2 := by
          have c53 := congrArg Prod.fst args.controls
          have s53 := congrArg Prod.fst post.saved.2.2.2.2.2.2
          simp only [savedControls] at c53 s53
          have fFile : f.file v = fp := by
            rcases hf with rfl | rfl | rfl <;> exact regsV.file
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · exact (congrArg (Value.get 64) (kept2.get 3 (by decide) (by decide))).trans
              (post.saved.1.trans ((congrArg (Value.get 64) args.bx).trans regsV.offset))
          · exact (congrArg (Value.get 64) (kept2.get 5 (by decide) (by decide))).trans
              (post.saved.2.1.trans ((congrArg (Value.get 64) args.bp).trans regsV.object))
          · change Value.get 64 w2[4] = _
            rw [kept2.get 4 (by decide) (by decide)]
            change Llama2c.word out.values 4 = _
            rw [post.rsp, args.stack]; change Llama2c.word v 4 - 8 + 8 = _; rw [BitVec.sub_add_cancel]; exact regsV.stack
          · exact (congrArg (Value.get 64) (kept2.get 12 (by decide) (by decide))).trans
              (post.saved.2.2.1.trans (args.savedFile.trans fFile))
          · exact (congrArg (Value.get 64) (kept2.get 13 (by decide) (by decide))).trans
              (post.saved.2.2.2.1.trans ((congrArg (Value.get 64) args.r13).trans regsV.limit))
          · exact (congrArg (Value.get 64) (kept2.get 53 (by decide) (by decide))).trans
              (s53.trans (c53.trans regsV.fs))
          · rw [kept2.get 22 (by decide) (by decide)]; exact post.df
        have mxcsrZ : mxcsrControlBits ((argsOf (Machine.ThreadContext.capture z.machine))[39].get 32) =
            mxcsrControlBits ((argsOf (Machine.ThreadContext.capture s₀))[39].get 32) := by
          have c39 := congrArg Prod.snd args.controls
          have s39 := congrArg Prod.snd post.saved.2.2.2.2.2.2
          simp only [savedControls] at c39 s39
          rw [zv 39 (by decide) (by decide), kept2.get 39 (by decide) (by decide), s39, c39, v39]
        obtain ⟨file1, bytes1⟩ := post.full one
        have fileZ : FileStateAt l J z.machine fp (pos + (f.size v).toNat) :=
          (file1.timers times2).reframe storeZ
        have spaceZ : Memory.space z.machine.external = Memory.space y.machine.external := by
          rw [storeZ, timersSpaceEq times2, post.space]
        have pipesZ : z.machine.external.pipes = y.machine.external.pipes := by
          rw [storeZ, timersPipesEq times2, post.pipes]
        have keptByteZ : ∀ (p : Ptr), p.toNat < Memory.userLimit →
            Apart y.machine.external p 1 (f.dst v k) (f.size v).toNat →
            Apart y.machine.external p 1 fp allocationBytes →
            Apart y.machine.external p 1 0x4180ac 4 →
            ((S - 80).toNat ≤ p.toNat ∨ p.toNat < (S + 8 + 968).toNat - 32712) →
            memByte z.machine.external p = memByte y.machine.external p := by
          intro p hp apD apFp apE hSt
          rw [storeZ, timersMemByteEq times2 p]
          exact post.keptByte p hp apD apFp apE hSt
        have fullBytesZ : ∀ t < (f.size v).toNat,
            memLoad z.machine.external (f.dst v k + BitVec.ofNat 64 t) 8 =
              (Spec.Llama2c.tokBytes.toList.getD (pos + t) 0).toBitVec := by
          intro t ht
          rw [storeZ, timersMemLoadEq times2]
          exact bytes1 t ht
        exact indexedToCutWeaken (next ⟨outside2.exhausted, state2, ag2, runZ, onlyZ, regsZ, frameZ, heapZ,
          physZ, fileZ, amort1.travel gapZ, mxcsrZ, spaceZ, pipesZ, keptByteZ, fullBytesZ⟩) (by omega)
      · have thread : guardNextThread f out.values w2 k2 =
            Build.block 22 Fn.build_tokenizer.b22 w2 k2 entryStack := by
          unfold guardNextThread; simp only [one, ↓reduceIte]
        rw [thread] at active2
        have zv (j : Nat) (hj : j < Reg.count) (m : j ∈ ([4, 5, 22, 53] : List Nat)) :=
          blockValReg active2 j hj (liveLoopShort j m)
        have pcS : Thread.pc image (Build.block 22 Fn.build_tokenizer.b22 w2 k2 entryStack) = some shortPc := by
          rw [builderPc rfl]
        have reZ := shortReentry ag2 active2.running (ripOfPc ag2 active2.running pcS)
        obtain ⟨frameZ, heapZ⟩ := assemble zv reZ
        have stdioZ := (stdioTimers post.stdio times2).sameStore (s' := z.machine) storeZ
        have zero : Llama2c.word out.values 0 = 0 := post.outcome.resolve_right one
        have consumedZ : ExitFile.consumed z.machine.external fp := by
          unfold ExitFile.consumed Musl.Stdio.field
          rw [storeZ, timersMemLoadEq times2, timersMemLoadEq times2]
          exact post.short zero
        have pristineZ : Pristine l z.machine := by
          let root := S + 8 + 968
          have pipesZ : z.machine.external.pipes = y.machine.external.pipes := by
            rw [storeZ, timersPipesEq times2, post.pipes]
          have pipeEq (id : PipeId) : Spec.Llama2c.pipeBytes z.machine id = Spec.Llama2c.pipeBytes y.machine id := by
            simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipesZ]
          obtain ⟨_, ownFp, _, _⟩ := fileY.stdio.heapFiles ⟨fp, .tokenizer⟩ List.mem_cons_self
          have invY := frame80.heap.inv
          have injY := frame80.heap.window.injective
          have floorW : 0x419000 ≤ root.toNat - 32712 := frame80.layout.stackBase
          have dataByteZ {p : Ptr} (lo : 0x416fa0 ≤ p.toNat) (hi : p.toNat + 1 ≤ 0x4180ac) :
              memByte z.machine.external p = memByte y.machine.external p := by
            have fP : FileHeap.Foreign (heapEnv l) p 1 := dataForeign lo (Nat.le_trans hi (by decide))
            have apFp : Apart y.machine.external p 1 fp allocationBytes :=
              injY.apart (Nat.le_trans hi (by decide)) (FileHeap.allocationAccess invY ownFp).1.1
                (alloc_foreign invY ownFp fP).symm
            have apErrno : Apart y.machine.external p 1 0x4180ac 4 :=
              injY.apart (Nat.le_trans hi (by decide)) (by decide) (.inl (by exact hi))
            have apDst : Apart y.machine.external p 1 (f.dst v k) (f.size v).toNat := by
              rcases dstAbove with ⟨a, n, ownA, subD⟩ | ⟨dstEq, szEq⟩
              · have rdA := (FileHeap.allocationAccess invY ownA).1
                exact injY.apart (Nat.le_trans hi (by decide)) (Nat.le_trans subD.2 rdA.1)
                  (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ subD (alloc_foreign invY ownA fP).symm)
              · change f.dst v k = S - 60 at dstEq
                rw [dstEq, szEq]
                have eq60 : S - 60 = root - BitVec.ofNat 64 1036 := by dsimp [root]; bv_omega
                have pos60 : (root - BitVec.ofNat 64 1036).toNat = root.toNat - 1036 := frame80.heap.window.at_ (k := 1036) (by decide)
                have rd60 := frame80.heap.window.readAt (k := 1036) (n := 4) (by decide) (by decide)
                rw [eq60]
                exact injY.apart (Nat.le_trans hi (by decide)) rd60.1
                  (.inl (by dsimp only; rw [pos60]; have := frame80.heap.window.low; omega))
            rw [storeZ, timersMemByteEq times2 p]
            exact post.keptByte p (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hi) (by decide)) apDst apFp apErrno
              (.inr (by dsimp only [root, S, s₀] at floorW ⊢; omega))
          have dataLoad64 {a : Ptr} (lo : 0x416fa0 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x4180ac) :
              memLoad z.machine.external a 64 = memLoad y.machine.external a 64 := by
            apply memLoad_congr; intro idx hidx
            have posB := toNat_add_ofNat (Nat.le_trans hi (by decide)) hidx
            exact dataByteZ (by rw [posB]; omega) (by rw [posB]; omega)
          refine fileY.pristine.ofFields (pipeEq _) (pipeEq _) frameZ.beforeChat.empty ?_
          intro sf hsf off hoff
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsf hoff
          rcases hsf with rfl | rfl <;> rcases hoff with rfl | rfl <;>
            (unfold Musl.Stdio.field; exact dataLoad64 (by decide) (by decide))
        have run22 : Running z l.tid (Build.block 22 Fn.build_tokenizer.b22 w2 z.machine.external entryStack) := by
          rw [storeZ]; exact active2.running
        have fin := shortReadExitOfCut cut frameZ heapZ physZ stdioZ consumedZ pristineZ
          outside2.exhausted state2 ag2 run22 onlyZ
        exact indexedToCutWeaken fin.1 (by have := frameZ.kernel.armedBound; omega))
  exact indexedToCutWeaken walked (by have := post.kernel.armedBound; omega)

/-! ### Shared byte-preservation helpers from `AfterGuardOk` (`keptByte`) -/

/-- Any byte in `[0x413000, 0x4180ac)` (covering `.rodata`, `gotFdopen`, `gs`,
    and `stdin` flags) is preserved across a loop `fread`. -/
private theorem lowStaticByteAfterRead {l entry H₀ f dsY J y v k fp pos i iAmort dsZ z w2}
    (ok : AfterGuardOk l entry H₀ f dsY J y v k fp pos i iAmort dsZ z w2)
    (frame80 : TokFrame l entry H₀ dsY J y.machine 80)
    (ownFp : (fp, allocationBytes) ∈ J.allocs)
    (dstAbove : (∃ a n, (a, n) ∈ J.allocs ∧ Within (f.dst v k, (f.size v).toNat) (a, n)) ∨
      (f.dst v k = reg (atPrefix l entry) .rsp - 60 ∧ (f.size v).toNat = 4))
    {p : Ptr} (lo : 0x413000 ≤ p.toNat) (hi : p.toNat + 1 ≤ 0x4180ac)
    (inSeg : (p.toNat + 1 ≤ 0x415de8) ∨ (0x416fa0 ≤ p.toNat)) :
    memByte z.machine.external p = memByte y.machine.external p := by
  let root := reg (atPrefix l entry) .rsp + 8 + 968
  have invY := frame80.heap.inv
  have injY := frame80.heap.window.injective
  have floorW : 0x419000 ≤ root.toNat - 32712 := frame80.layout.stackBase
  have fP : FileHeap.Foreign (heapEnv l) p 1 := by
    rcases inSeg with hRo | hDa
    · exact rodataForeign lo hRo
    · exact dataForeign hDa (Nat.le_trans hi (by decide))
  have apFp : Apart y.machine.external p 1 fp allocationBytes :=
    injY.apart (Nat.le_trans hi (by decide)) (FileHeap.allocationAccess invY ownFp).1.1
      (alloc_foreign invY ownFp fP).symm
  have apErrno : Apart y.machine.external p 1 0x4180ac 4 :=
    injY.apart (Nat.le_trans hi (by decide)) (by decide) (.inl hi)
  have apDst : Apart y.machine.external p 1 (f.dst v k) (f.size v).toNat := by
    rcases dstAbove with ⟨a, n, ownA, subD⟩ | ⟨dstEq, szEq⟩
    · have rdA := (FileHeap.allocationAccess invY ownA).1
      exact injY.apart (Nat.le_trans hi (by decide)) (Nat.le_trans subD.2 rdA.1)
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ subD (alloc_foreign invY ownA fP).symm)
    · rw [dstEq, szEq]
      have eq60 : reg (atPrefix l entry) .rsp - 60 = root - BitVec.ofNat 64 1036 := by
        dsimp [root]; bv_omega
      have pos60 : (root - BitVec.ofNat 64 1036).toNat = root.toNat - 1036 := frame80.heap.window.at_ (k := 1036) (by decide)
      have rd60 := frame80.heap.window.readAt (k := 1036) (n := 4) (by decide) (by decide)
      rw [eq60]
      exact injY.apart (Nat.le_trans hi (by decide)) rd60.1 (.inl (by dsimp only; rw [pos60]; have := frame80.heap.window.low; omega))
  exact ok.keptByte p (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hi) (by decide)) apDst apFp apErrno (.inr (by change p.toNat < root.toNat - 32712; omega))

/-- Any byte in the tokenizer `Object` `(base + 368, 544)` is preserved across a loop `fread`. -/
private theorem objectLoadAfterRead {l entry H₀ f dsY J y v k fp pos i iAmort dsZ z w2}
    (ok : AfterGuardOk l entry H₀ f dsY J y v k fp pos i iAmort dsZ z w2)
    (frame80 : TokFrame l entry H₀ dsY J y.machine 80)
    (ownFp : (fp, allocationBytes) ∈ J.allocs)
    (dstApart : (∃ a n, (a, n) ∈ J.allocs ∧ Within (f.dst v k, (f.size v).toNat) (a, n)) ∨
      (f.dst v k = reg (atPrefix l entry) .rsp - 60 ∧ (f.size v).toNat = 4))
    {off bits : Nat} (fit : off + bits / 8 ≤ 544) :
    memLoad z.machine.external (reg (atPrefix l entry) .rsp + 8 + 368 + BitVec.ofNat 64 off) bits =
      memLoad y.machine.external (reg (atPrefix l entry) .rsp + 8 + 368 + BitVec.ofNat 64 off) bits := by
  let S := reg (atPrefix l entry) .rsp
  let root := S + 8 + 968
  have invY := frame80.heap.inv
  have injY := frame80.heap.window.injective
  have floorW : 0x419000 ≤ root.toNat - 32712 := frame80.layout.stackBase
  have lowW := frame80.heap.window.low
  have pos80 : (root - BitVec.ofNat 64 1056).toNat = root.toNat - 1056 := frame80.heap.window.at_ (k := 1056) (by decide)
  have eq80 : S - 80 = root - BitVec.ofNat 64 1056 := by dsimp [root]; bv_omega
  have posObj := frame80.heap.window.at_ (k := 600) (by decide)
  have eqObj : S + 8 + 368 = root - BitVec.ofNat 64 600 := by dsimp [root]; bv_omega
  have rdObj : Readable y.machine.external (S + 8 + 368) 544 := by
    rw [eqObj]; exact frame80.heap.window.readAt (k := 600) (n := 544) (by decide) (by decide)
  apply memLoad_congr
  intro idx hidx
  have stepAddr : S + 8 + 368 + BitVec.ofNat 64 off + BitVec.ofNat 64 idx =
      S + 8 + 368 + BitVec.ofNat 64 (off + idx) := by rw [BitVec.ofNat_add, BitVec.add_assoc]
  rw [stepAddr]
  have posB : (S + 8 + 368 + BitVec.ofNat 64 (off + idx)).toNat = root.toNat - 600 + (off + idx) := by
    rw [toNat_add_ofNat rdObj.1 (by omega : off + idx < 544), eqObj, posObj]
  have inW : InWindow root 32712 56 (S + 8 + 368 + BitVec.ofNat 64 (off + idx), 1) := by
    refine ⟨600 - (off + idx), by omega, by omega, ?_⟩
    dsimp [root]
    have h600 : (600 : Nat) = (off + idx) + (600 - (off + idx)) := by omega
    have hbv : (BitVec.ofNat 64 600 : BitVec 64) = BitVec.ofNat 64 (off + idx) + BitVec.ofNat 64 (600 - (off + idx)) := by
      rw [← BitVec.ofNat_add, ← h600]
    bv_omega
  have fB : FileHeap.Foreign (heapEnv l) (S + 8 + 368 + BitVec.ofNat 64 (off + idx)) 1 := by
    obtain ⟨area, harea, loA, hiA⟩ := frame80.layout.stackForeign
    have subW := Llama2c.Calls.HeapHere.within frame80.heap.window inW
    exact ⟨area, harea, Nat.le_trans loA subW.1, Nat.le_trans subW.2 hiA⟩
  have limB : (S + 8 + 368 + BitVec.ofNat 64 (off + idx)).toNat + 1 ≤ Memory.userLimit := by
    have := rdObj.1; rw [toNat_add_ofNat rdObj.1 (by omega : off + idx < 544)]; omega
  have apFp : Apart y.machine.external _ 1 fp allocationBytes :=
    injY.apart limB (FileHeap.allocationAccess invY ownFp).1.1 (alloc_foreign invY ownFp fB).symm
  have apErrno : Apart y.machine.external (S + 8 + 368 + BitVec.ofNat 64 (off + idx)) 1 0x4180ac 4 :=
    injY.apart limB (by decide) (.inr (by change 0x4180ac + 4 ≤ _; rw [posB]; omega))
  have apDst : Apart y.machine.external (S + 8 + 368 + BitVec.ofNat 64 (off + idx)) 1 (f.dst v k) (f.size v).toNat := by
    rcases dstApart with ⟨a, n, ownA, subD⟩ | ⟨dstEq, szEq⟩
    · have rdA := (FileHeap.allocationAccess invY ownA).1
      exact injY.apart limB (Nat.le_trans subD.2 rdA.1)
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ subD (alloc_foreign invY ownA fB).symm)
    · change f.dst v k = S - 60 at dstEq
      rw [dstEq, szEq]
      have eq60 : S - 60 = root - BitVec.ofNat 64 1036 := by dsimp [root]; bv_omega
      have pos60 : (root - BitVec.ofNat 64 1036).toNat = root.toNat - 1036 := frame80.heap.window.at_ (k := 1036) (by decide)
      have rd60 := frame80.heap.window.readAt (k := 1036) (n := 4) (by decide) (by decide)
      rw [eq60]
      exact injY.apart limB rd60.1 (.inr (by dsimp only; rw [posB, pos60]; omega))
  exact ok.keptByte _ (by omega) apDst apFp apErrno (.inl (by rw [eq80, pos80, posB]; omega))

/-- Any live heap allocation `(q, m) ∈ J.allocs` disjoint from `fp` and from the
    read destination `(f.dst v k, (f.size v).toNat)` has all its bytes preserved
    across the loop `fread`. -/
private theorem allocBytesAfterRead {l entry H₀ f dsY J y v k fp pos i iAmort dsZ z w2}
    (ok : AfterGuardOk l entry H₀ f dsY J y v k fp pos i iAmort dsZ z w2)
    (frame80 : TokFrame l entry H₀ dsY J y.machine 80)
    (ownFp : (fp, allocationBytes) ∈ J.allocs)
    {q : Ptr} {m : Nat} (ownQ : (q, m) ∈ J.allocs) (neFp : q ≠ fp)
    (apartDst : ∀ idx < m, Apart y.machine.external (q + BitVec.ofNat 64 idx) 1 (f.dst v k) (f.size v).toNat) :
    BytesKept y.machine.external z.machine.external [(q, m)] := by
  let S := reg (atPrefix l entry) .rsp
  let root := S + 8 + 968
  have invY := frame80.heap.inv
  have injY := frame80.heap.window.injective
  have rdQ := (FileHeap.allocationAccess invY ownQ).1
  have rdFp := (FileHeap.allocationAccess invY ownFp).1
  have djFp : NumDisjoint (q, m) (fp, allocationBytes) := FileHeap.allocationApart invY ownQ ownFp neFp
  have djStack : NumDisjoint (q, m) (root - 32712, 32712 + 56) :=
    alloc_foreign invY ownQ frame80.layout.stackForeign
  have djErrno : NumDisjoint (q, m) (0x4180ac, 4) :=
    alloc_foreign invY ownQ (dataForeign (by decide) (by decide))
  have pos80 : (root - BitVec.ofNat 64 1056).toNat = root.toNat - 1056 := frame80.heap.window.at_ (k := 1056) (by decide)
  have eq80 : S - 80 = root - BitVec.ofNat 64 1056 := by dsimp [root]; bv_omega
  have posLow : (root - 32712).toNat = root.toNat - 32712 := frame80.heap.window.at_ (k := 32712) (Nat.le_refl _)
  have lowW := frame80.heap.window.low
  intro r hr idx hidx
  obtain rfl := List.mem_singleton.mp hr
  have posB := toNat_add_ofNat rdQ.1 hidx
  have subB : Within (q + BitVec.ofNat 64 idx, 1) (q, m) := by
    unfold Within; dsimp only at posB ⊢; rw [posB]; omega
  have apFp : Apart y.machine.external _ 1 fp allocationBytes :=
    injY.apart (by rw [posB]; have := rdQ.1; omega) rdFp.1
      (NumDisjoint.within subB ⟨Nat.le_refl _, Nat.le_refl _⟩ djFp)
  have apErrno : Apart y.machine.external _ 1 0x4180ac 4 :=
    injY.apart (by rw [posB]; have := rdQ.1; omega) (by decide)
      (NumDisjoint.within subB ⟨Nat.le_refl _, Nat.le_refl _⟩ djErrno)
  have hSt : (S - 80).toNat ≤ (q + BitVec.ofNat 64 idx).toNat ∨
      (q + BitVec.ofNat 64 idx).toNat < root.toNat - 32712 := by
    rcases djStack with l1 | r1
    · exact .inr (by dsimp only at l1; rw [posLow] at l1; rw [posB]; omega)
    · exact .inl (by dsimp only at r1; rw [posLow] at r1; rw [eq80, pos80, posB]; omega)
  exact ok.keptByte _ (by rw [posB]; have := rdQ.1; omega) (apartDst idx hidx) apFp apErrno hSt

/-- Reconstruct `Build.Object` at `z.machine.external` from `y.machine.external`. -/
private theorem objectAfterRead {l entry H₀ f dsY J y v k fp pos i iAmort dsZ z w2 tables}
    (ok : AfterGuardOk l entry H₀ f dsY J y v k fp pos i iAmort dsZ z w2)
    (frame80 : TokFrame l entry H₀ dsY J y.machine 80)
    (ownFp : (fp, allocationBytes) ∈ J.allocs)
    (dstApart : (∃ a n, (a, n) ∈ J.allocs ∧ Within (f.dst v k, (f.size v).toNat) (a, n)) ∨
      (f.dst v k = reg (atPrefix l entry) .rsp - 60 ∧ (f.size v).toNat = 4))
    (old : Build.Object y.machine.external (reg (atPrefix l entry) .rsp + 8 + 368) tables) :
    Build.Object z.machine.external (reg (atPrefix l entry) .rsp + 8 + 368) tables := by
  let S := reg (atPrefix l entry) .rsp
  have ld {off bits : Nat} (fit : off + bits / 8 ≤ 544) :=
    objectLoadAfterRead ok frame80 ownFp dstApart fit
  refine ⟨⟨old.read.1, Accessible.of_space' ok.space old.read.2⟩,
    by simpa using (ld (off := 0) (bits := 64) (by decide)).trans (by simpa using old.vocab),
    (ld (off := 8) (bits := 64) (by decide)).trans old.scores,
    (ld (off := 16) (bits := 64) (by decide)).trans old.sorted,
    (ld (off := 24) (bits := 32) (by decide)).trans old.count,
    (ld (off := 28) (bits := 32) (by decide)).trans old.maximum,
    fun c => ?_⟩
  have hc : 2 * c.toNat + 32 + 1 < 544 := by have := c.toNat_lt; omega
  have e1 : S + 8 + 368 + BitVec.ofNat 64 (2 * c.toNat) + 32 =
      S + 8 + 368 + BitVec.ofNat 64 (2 * c.toNat + 32) := by rw [BitVec.ofNat_add]; bv_omega
  have e2 : S + 8 + 368 + BitVec.ofNat 64 (2 * c.toNat) + 32 + 1 =
      S + 8 + 368 + BitVec.ofNat 64 (2 * c.toNat + 33) := by rw [BitVec.ofNat_add]; bv_omega
  exact ⟨by rw [e1]; exact (ld (off := 2 * c.toNat + 32) (bits := 8) (by omega)).trans (by rw [← e1]; exact (old.byte c).1),
    by rw [e2]; exact (ld (off := 2 * c.toNat + 33) (bits := 8) (by omega)).trans (by rw [← e2]; exact (old.byte c).2)⟩

/-- Reconstruct `StdioImageFacts` and `gs` at `z.machine` from `y.machine`. -/
private theorem imageGsAfterRead {l entry H₀ f dsY J y v k fp pos i iAmort dsZ z w2}
    (ok : AfterGuardOk l entry H₀ f dsY J y v k fp pos i iAmort dsZ z w2)
    (frame80 : TokFrame l entry H₀ dsY J y.machine 80)
    (ownFp : (fp, allocationBytes) ∈ J.allocs)
    (dstApart : (∃ a n, (a, n) ∈ J.allocs ∧ Within (f.dst v k, (f.size v).toNat) (a, n)) ∨
      (f.dst v k = reg (atPrefix l entry) .rsp - 60 ∧ (f.size v).toNat = 4))
    (imgY : StdioImageFacts l y.machine)
    (gsY : Readable y.machine.external 0x417324 4 ∧ memLoad y.machine.external 0x417324 32 = 64) :
    StdioImageFacts l z.machine ∧
      (Readable z.machine.external 0x417324 4 ∧ memLoad z.machine.external 0x417324 32 = 64) := by
  have ldData {q : Ptr} {bits : Nat} (lo : 0x416fa0 ≤ q.toNat) (hi : q.toNat + bits / 8 ≤ 0x4180ac) :
      memLoad z.machine.external q bits = memLoad y.machine.external q bits := by
    apply memLoad_congr
    intro idx hidx
    have posB := toNat_add_ofNat (Nat.le_trans hi (by decide)) hidx
    exact lowStaticByteAfterRead ok frame80 ownFp dstApart
      (by rw [posB]; omega) (by rw [posB]; omega) (.inr (by rw [posB]; omega))
  refine ⟨⟨⟨fun q n lo hi => ⟨(imgY.1.access q n lo hi).1, Accessible.of_space' ok.space (imgY.1.access q n lo hi).2⟩,
      fun q lo hi => (lowStaticByteAfterRead ok frame80 ownFp dstApart lo (Nat.le_trans hi (by decide)) (.inl hi)).trans
        (imgY.1.byte q lo hi),
      ok.frame.heap.window.injective⟩,
    (ldData (by decide) (by decide)).trans imgY.2.1,
    fun eof => by
      have eofY : (Musl.Stdio.field y.machine.external Musl.Stdio.stdin 0 32 &&& 16) ≠ 0 := by
        unfold Musl.Stdio.field at eof ⊢; rwa [ldData (by decide) (by decide)] at eof
      have pbEq : Llama2c.pipeBytes z.machine l.ports.source =
          Llama2c.pipeBytes y.machine l.ports.source := by
        simp only [Llama2c.pipeBytes, KernelData.pipe?, ok.pipes]
      rw [pbEq]; exact imgY.2.2 eofY⟩,
    ⟨⟨gsY.1.1, Accessible.of_space' ok.space gsY.1.2⟩, (ldData (by decide) (by decide)).trans gsY.2⟩⟩

/-! ### Helper: transport `FileStateAt`, `LoopExtra`, `Object`, `Records` across a single CALL push `(S - 80, 8)` -/

private theorem pushStaticLoad {l entry H₀ ds J} {s y : KernelState} {val : BitVec 64}
    (frame : TokFrame l entry H₀ ds J s 72)
    (stored : y.external = memStore s.external (reg (atPrefix l entry) .rsp - 80) val)
    {p : Ptr} {bits : Nat} (hi : p.toNat + bits / 8 ≤ 0x419000) :
    memLoad y.external p bits = memLoad s.external p bits := by
  let S := reg (atPrefix l entry) .rsp
  let root := S + 8 + 968
  have fr : KeptBytes s.external y.external [(S - 80, 8)] := stored ▸ KeptBytes.store _ _ _
  have w := frame.heap.window
  have floorW : 0x419000 ≤ root.toNat - 32712 := frame.layout.stackBase
  have pos80 : (root - BitVec.ofNat 64 1056).toNat = root.toNat - 1056 := w.at_ (k := 1056) (by decide)
  have eq80 : S - 80 = root - BitVec.ofNat 64 1056 := by dsimp [root]; bv_omega
  have rd80 := w.readAt (k := 1056) (n := 8) (by decide) (by decide)
  apply fr.load (Nat.le_trans hi (by decide))
  intro r hr; obtain rfl := List.mem_singleton.mp hr
  rw [eq80]
  exact w.injective.apart (Nat.le_trans hi (by decide)) rd80.1 (.inl (by dsimp only; rw [pos80]; have := w.low; omega))

private theorem pushStackLoad {l entry H₀ ds J} {s y : KernelState} {val : BitVec 64}
    (frame : TokFrame l entry H₀ ds J s 72)
    (stored : y.external = memStore s.external (reg (atPrefix l entry) .rsp - 80) val)
    {kOff bits : Nat} (hk : kOff ≤ 1048) (hfit : bits / 8 ≤ kOff + 56) :
    memLoad y.external (reg (atPrefix l entry) .rsp + 8 + 968 - BitVec.ofNat 64 kOff) bits =
      memLoad s.external (reg (atPrefix l entry) .rsp + 8 + 968 - BitVec.ofNat 64 kOff) bits := by
  let S := reg (atPrefix l entry) .rsp
  let root := S + 8 + 968
  have fr : KeptBytes s.external y.external [(S - 80, 8)] := stored ▸ KeptBytes.store _ _ _
  have w := frame.heap.window
  have eq80 : S - 80 = root - BitVec.ofNat 64 1056 := by dsimp [root]; bv_omega
  have rd := w.readAt (k := kOff) (n := bits / 8) (by omega) hfit
  apply fr.load rd.1
  intro r hr; obtain rfl := List.mem_singleton.mp hr
  rw [eq80]
  exact w.apartAt (by omega) (by decide) hfit (by change 8 ≤ 1056 + 56; decide) (.inr (by omega))

private theorem pushAllocBytes {l entry H₀ ds J} {s y : KernelState} {val : BitVec 64}
    (frame : TokFrame l entry H₀ ds J s 72)
    (stored : y.external = memStore s.external (reg (atPrefix l entry) .rsp - 80) val)
    {q : Ptr} {m : Nat} (ownQ : (q, m) ∈ J.allocs) :
    BytesKept s.external y.external [(q, m)] := by
  let S := reg (atPrefix l entry) .rsp
  let root := S + 8 + 968
  have fr : KeptBytes s.external y.external [(S - 80, 8)] := stored ▸ KeptBytes.store _ _ _
  have inv := frame.heap.inv
  have w := frame.heap.window
  have rdQ := (FileHeap.allocationAccess inv ownQ).1
  have eq80 : S - 80 = root - BitVec.ofNat 64 1056 := by dsimp [root]; bv_omega
  have rd80 := w.readAt (k := 1056) (n := 8) (by decide) (by decide)
  have sub80 : Within (S - 80, 8) (root - 32712, 32712 + 56) := Llama2c.Calls.HeapHere.within w ⟨1056, by decide, by change 8 ≤ 1056 + 56; decide, eq80⟩
  have dj : NumDisjoint (q, m) (S - 80, 8) :=
    NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ sub80 (alloc_foreign inv ownQ frame.layout.stackForeign)
  intro r hr idx hidx
  obtain rfl := List.mem_singleton.mp hr
  have posB := toNat_add_ofNat rdQ.1 hidx
  have subB : Within (q + BitVec.ofNat 64 idx, 1) (q, m) := by unfold Within; dsimp only at posB ⊢; rw [posB]; omega
  apply fr.bytes _ (by rw [posB]; have := rdQ.1; omega)
  intro w' hw'; obtain rfl := List.mem_singleton.mp hw'
  exact w.injective.apart (by rw [posB]; have := rdQ.1; omega) (eq80 ▸ rd80.1)
    (NumDisjoint.within subB ⟨Nat.le_refl _, Nat.le_refl _⟩ dj)

/-! ### Stage 1: `scoreReadStage` (`LoopHead i` → `ScorePhase i`) -/

/-- Launch-uniform budget of Stage 1 (`scoreRead`). -/
noncomputable def scoreReadCost (l : Launch) (regularBudget nullBudget : Nat) : Nat :=
  max nullBudget
    ((shortReadBudget + armedCount l.initial.external) + (2 + armedCount l.initial.external) + regularBudget) +
    (callLength .score + armedCount l.initial.external)

set_option maxHeartbeats 4000000 in
/-- **Stage 1 (`scoreRead`).** From `LoopHead (LoopFileState l entry H₀)` at
    record `i < 32000`, enter block 12 (`0x404440`), run `readWalk .score` to
    `fread`:
    - if `tables.scores = 0`, `i = 0` and `dst = 0`, closing via `seam.nullRead`;
    - if `tables.scores ≠ 0`, read 4 bytes into `tables.score i` via
      `seam.regularRead`, run `guardWalk .score`, route short reads to
      `shortReadExitOfCut`, and deliver `ScorePhase` at block 14 (`0x404463`). -/
theorem scoreReadStage {regularBudget nullBudget l entry H₀ ds i J fp b}
    (cut : CutState l .tokenizer entry H₀)
    (seam : LoopReadSeam regularBudget nullBudget l entry H₀)
    (head : LoopHead (LoopFileState l entry H₀) (TokFrame l entry H₀) l entry ds i J fp)
    (lt : i < 32000)
    (next : ∀ {ds' J' x' v'}, ScorePhase l entry H₀ ds' J' x' head.tables fp i v' →
      TokCont l entry ds' x'.machine b) :
    TokCont l entry ds (atPrefix l ds) (b + scoreReadCost l regularBudget nullBudget) := by
  let s₀ := atPrefix l entry
  let S := reg s₀ .rsp
  let base := S + 8
  let root := base + 968
  let s := atPrefix l ds
  let v := argsOf (Machine.ThreadContext.capture s)
  obtain ⟨x, xm, ag0, run0, only0, regs0⟩ :
      ∃ x : State image, x.machine = s ∧ Agrees instrs.lifting x ∧
        Running x l.tid (loopThread v x.machine.external) ∧ OnlyTask x.machine l.tid ∧
        Build.RecordRegs (mainCaller s₀) i fp 0x418078 v := by
    obtain ⟨xm, ag, run, only, regs⟩ := loopHeadEnter head lt
    exact ⟨_, xm, ag, by rw [xm]; exact run, only, regs⟩
  have fileSize : 28 < allocationBytes := by decide
  have file0 : FileStateAt l J x.machine fp (Build.filePos i) := xm.symm ▸ head.file.1
  have extra0 : LoopExtra l entry H₀ ds J x.machine fp i := xm.symm ▸ head.file.2
  have frame0 : TokFrame l entry H₀ ds J x.machine 72 := xm.symm ▸ head.frame
  have v4 : Llama2c.word v 4 = S - 72 := by rw [regs0.stack, mainCaller_rsp]; dsimp only [S, s₀]; bv_omega
  have v5 : Llama2c.word v 5 = base + 368 := by rw [regs0.object, mainCaller_rsp]; dsimp only [base, S, s₀]; bv_omega
  have room0 : Build.Field.score.room v x.machine.external := by
    change Readable x.machine.external (Llama2c.word v 5 + 8) 8
    rw [v5, show base + 368 + 8 = root - BitVec.ofNat 64 592 by dsimp [root, base]; bv_omega]
    exact frame0.heap.window.readAt (k := 592) (n := 8) (by decide) (by decide)
  have push0 : Writable image.code x.machine.external (Build.slot v) 8 := by
    change Writable image.code x.machine.external (Llama2c.word v 4 - 8) 8
    rw [v4, show S - 72 - 8 = root - BitVec.ofNat 64 1056 by dsimp [root, base]; bv_omega]
    exact frame0.heap.window.writeAt (k := 1056) (n := 8) (by decide) (by decide)
  have src0 : ReadSource l entry H₀ .score x v := ⟨⟨ds, J, frame0⟩, extra0.physical.safe, room0, push0⟩
  have initJ : J.ctx.initDone ≠ 0 := by
    obtain ⟨_, ownFp, _, _⟩ := file0.stdio.heapFiles ⟨fp, .tokenizer⟩ List.mem_cons_self
    exact Llama2c.Calls.initOfAlloc head.heap.inv ownFp
  have v39 : mxcsrControlBits (v[39].get 32) =
      mxcsrControlBits ((argsOf (Machine.ThreadContext.capture s₀))[39].get 32) := by
    have := extra0.mxcsr; rw [xm] at this; exact this
  let B := max nullBudget
    ((b + (shortReadBudget + armedCount l.initial.external) + (2 + armedCount l.initial.external)) + regularBudget)
  have walked := readWalk (f := .score) (entry := entry) src0 head.exhausted xm.symm ag0 run0 only0 (b := B)
    (fun {now y th} hpos agY runY onlyY pcY => by
      obtain ⟨p, k, w, rfl, outside, stateY, times, args, stored, rfl, entered, activeY, onlyY'⟩ :=
        hpos.atEntry src0 runY pcY
      obtain ⟨frame80, heapY, physY⟩ := readCallState (f := .score) (v := v) cut frame0 head.heap
        extra0.physical initJ ag0 run0 rfl times args outside stateY stored activeY
      obtain ⟨moved, _⟩ := frame0.timers extra0.physical.safe times
      have slotEq : Build.slot v = S - 80 := by change Llama2c.word v 4 - 8 = _; rw [v4]; bv_omega
      have stored' : y.machine.external = memStore k (S - 80) Build.Field.score.pc := by
        rw [stored, ← slotEq]; rfl
      have wrPushK : Writable Img.code k (S - 80) 8 := by
        rw [show S - 80 = root - BitVec.ofNat 64 1056 by dsimp [root, base]; bv_omega]
        exact moved.heap.window.writeAt (k := 1056) (n := 8) (by decide) (by decide)
      have retWordY : memLoad y.machine.external (S - 80) 64 = Build.Field.score.pc := by
        rw [stored']; exact memLoad_memStore_kernel Img.code k (S - 80) (by decide) (by decide) _ wrPushK
      have frPush : KeptBytes k y.machine.external [(S - 80, 8)] := stored' ▸ KeptBytes.store _ _ _
      have fileK : FileStateAt l J {x.machine with external := k} fp (Build.filePos i) := file0.timers times
      obtain ⟨_, ownFp, _, _⟩ := fileK.stdio.heapFiles ⟨fp, .tokenizer⟩ List.mem_cons_self
      have fileY : FileStateAt l J y.machine fp (Build.filePos i) :=
        fileStateAt_of_kept moved.heap.inv frPush
          (fun _ hi => pushStaticLoad moved stored' (Nat.le_trans hi (by decide)))
          (pushAllocBytes moved stored' ownFp) physY.pipe fileK
      have closedStart := frame0.outside cut.closed
      have gap0 := OrdinaryTravel.noReturn outside.noEntry closedStart.noCrossing
      have amortY : AmortizedReceipts l (ds ++ p) i := extra0.amortized.travel gap0
      have dstEq : Build.Field.score.dst v k = head.tables.score i := by
        change memLoad k (Llama2c.word v 5 + 8) 64 + Llama2c.word v 3 = head.tables.scores + BitVec.ofNat 64 (4 * i)
        rw [v5, regs0.offset, timersMemLoadEq times, xm]
        have sc := head.objectWords.scores
        rw [head.objectAtEntry] at sc
        rw [sc]
      by_cases hScores : head.tables.scores = 0
      · have iZero : i = 0 := by
          rcases head.records with rfl | recs
          · rfl
          · exact (Free.alloc_nonzero head.heap.inv recs.scores hScores).elim
        have dstZero : Build.Field.score.dst v k = 0 := by
          rw [dstEq]; unfold Llama2c.BuildTokenizer.Tables.score; rw [hScores]; simp [iZero]
        have zeroY : (Memory.space y.machine.external).mappingAt? 0 = none := by
          rw [frPush.space, timersSpaceEq times]; exact extra0.zero
        exact indexedToCutWeaken
          (seam.nullRead (.inl rfl) (by change 0 < 4; decide) (by change 4 ≤ 27; decide) dstZero zeroY
            regs0.file slotEq v5 regs0.fs regs0.df retWordY
            frame80 heapY physY fileY args stored outside.exhausted stateY agY runY onlyY')
          (by dsimp only [B]; omega)
      · have ownSco : (head.tables.scores, 128000) ∈ J.allocs := head.tableAlloc.2.resolve_left hScores
        have scoNeFp : head.tables.scores ≠ fp :=
          allocNeOfSizeNe frame80.heap.inv ownSco ownFp (by decide) (by decide) (by decide)
        have rdScoK := (FileHeap.allocationAccess moved.heap.inv ownSco).1
        have scoAddr : (head.tables.score i).toNat = head.tables.scores.toNat + 4 * i :=
          toNat_add_ofNat rdScoK.1 (by omega : 4 * i < 128000)
        have withinSco : Within (Build.Field.score.dst v k, (Build.Field.score.size v).toNat)
            (head.tables.scores, 128000) := by
          rw [dstEq]; change head.tables.scores.toNat ≤ (head.tables.score i).toNat ∧
            (head.tables.score i).toNat + 4 ≤ head.tables.scores.toNat + 128000
          rw [scoAddr]; omega
        have valid := Calls.Tokenizer.Frozen.entries.atCursor lt
        have fits : Build.filePos i + 4 ≤ Spec.Llama2c.tokLen := by
          have bound : Build.filePos i + 8 + Build.bytesAt i ≤ Spec.Llama2c.tokBytes.size := valid.fits
          have hsz : Spec.Llama2c.tokBytes.size = Spec.Llama2c.tokLen := by decide +kernel
          omega
        have callRes := seam.regularRead (.inl rfl) (by change 0 < 4; decide) (by change 4 ≤ 27; decide) fits
          (.inl ⟨head.tables.scores, 128000, ownSco, scoNeFp, withinSco⟩)
          regs0.file slotEq regs0.fs regs0.df retWordY
          frame80 heapY physY fileY args stored outside.exhausted stateY agY runY onlyY'
          (b := b + (shortReadBudget + armedCount l.initial.external) + (2 + armedCount l.initial.external))
          (fun {ds1 y1 out} post =>
            afterRegularRead (.inl rfl) cut initJ regs0 v39 frame80 heapY fileY
              (.inl ⟨head.tables.scores, 128000, ownSco, withinSco⟩) amortY args post
              (fun {dsZ z w2} ok => by
                have extraK := extra0.timers times
                -- `Object` at `y.machine` (across `frPush`) and then `z.machine`
                have objY : Build.Object y.machine.external (base + 368) head.tables := by
                  have objK : Build.Object k (base + 368) head.tables := by
                    have o0 : Build.Object x.machine.external (base + 368) head.tables := by
                      rw [xm]; exact head.objectAtEntry ▸ head.objectWords
                    exact ⟨readableTimers o0.read times, (timersMemLoadEq times _ _).trans o0.vocab,
                      (timersMemLoadEq times _ _).trans o0.scores, (timersMemLoadEq times _ _).trans o0.sorted,
                      (timersMemLoadEq times _ _).trans o0.count, (timersMemLoadEq times _ _).trans o0.maximum,
                      fun c => ⟨(timersMemLoadEq times _ _).trans (o0.byte c).1, (timersMemLoadEq times _ _).trans (o0.byte c).2⟩⟩
                  have objLd {off bits : Nat} (fit : off + bits / 8 ≤ 544) :
                      memLoad y.machine.external (base + 368 + BitVec.ofNat 64 off) bits =
                        memLoad k (base + 368 + BitVec.ofNat 64 off) bits := by
                    have eqA : base + 368 + BitVec.ofNat 64 off = root - BitVec.ofNat 64 (600 - off) := by
                      dsimp [root, base]
                      have h600 : (600 : Nat) = off + (600 - off) := by omega
                      have hbv : (BitVec.ofNat 64 600 : BitVec 64) = BitVec.ofNat 64 off + BitVec.ofNat 64 (600 - off) := by
                        rw [← BitVec.ofNat_add, ← h600]
                      bv_omega
                    rw [eqA]; exact pushStackLoad moved stored' (by omega) (by omega)
                  refine ⟨frPush.readable objK.read,
                    by simpa using (objLd (off := 0) (bits := 64) (by decide)).trans (by simpa using objK.vocab),
                    (objLd (off := 8) (bits := 64) (by decide)).trans objK.scores,
                    (objLd (off := 16) (bits := 64) (by decide)).trans objK.sorted,
                    (objLd (off := 24) (bits := 32) (by decide)).trans objK.count,
                    (objLd (off := 28) (bits := 32) (by decide)).trans objK.maximum,
                    fun c => ?_⟩
                  have hc : 2 * c.toNat + 32 + 1 < 544 := by have := c.toNat_lt; omega
                  have e1 : base + 368 + BitVec.ofNat 64 (2 * c.toNat) + 32 =
                      base + 368 + BitVec.ofNat 64 (2 * c.toNat + 32) := by rw [BitVec.ofNat_add]; bv_omega
                  have e2 : base + 368 + BitVec.ofNat 64 (2 * c.toNat) + 32 + 1 =
                      base + 368 + BitVec.ofNat 64 (2 * c.toNat + 33) := by rw [BitVec.ofNat_add]; bv_omega
                  exact ⟨by rw [e1]; exact (objLd (off := 2 * c.toNat + 32) (bits := 8) (by omega)).trans (by rw [← e1]; exact (objK.byte c).1),
                    by rw [e2]; exact (objLd (off := 2 * c.toNat + 33) (bits := 8) (by omega)).trans (by rw [← e2]; exact (objK.byte c).2)⟩
                have dstApart : (∃ a n, (a, n) ∈ J.allocs ∧ Within (Build.Field.score.dst v k, (Build.Field.score.size v).toNat) (a, n)) ∨
                    (Build.Field.score.dst v k = S - 60 ∧ (Build.Field.score.size v).toNat = 4) :=
                  .inl ⟨head.tables.scores, 128000, ownSco, withinSco⟩
                have objZ := objectAfterRead ok frame80 ownFp dstApart objY
                -- `StdioImageFacts` + `gs` at `y` and `z`
                have imgY : StdioImageFacts l y.machine := by
                  obtain ⟨_, eqFr⟩ := frPush.eq
                  refine ⟨⟨fun q n lo hi => frPush.readable (extraK.stdioImage.1.access q n lo hi),
                      fun q lo hi => by
                        have h8 := pushStaticLoad moved stored' (p := q) (bits := 8) (Nat.le_trans hi (by decide))
                        have hb : memByte y.machine.external q = memByte k q := by
                          have := congrArg BitVec.toNat h8; simp [memLoad] at this; exact UInt8.toNat_inj.mp this
                        exact hb.trans (extraK.stdioImage.1.byte q lo hi),
                      frame80.heap.window.injective⟩,
                    (pushStaticLoad moved stored' (by decide)).trans extraK.stdioImage.2.1,
                    fun eof => by
                      have eofK : (Musl.Stdio.field k Musl.Stdio.stdin 0 32 &&& 16) ≠ 0 := by
                        unfold Musl.Stdio.field at eof ⊢; rwa [pushStaticLoad moved stored' (by decide)] at eof
                      have pEq : y.machine.external.pipes = k.pipes := by rw [eqFr]
                      have pbEq : Llama2c.pipeBytes y.machine l.ports.source =
                          Llama2c.pipeBytes {x.machine with external := k} l.ports.source := by
                        simp only [Llama2c.pipeBytes, KernelData.pipe?, pEq]
                      rw [pbEq]; exact extraK.stdioImage.2.2 eofK⟩
                have gsY : Readable y.machine.external 0x417324 4 ∧ memLoad y.machine.external 0x417324 32 = 64 :=
                  ⟨frPush.readable extraK.gs.1, (pushStaticLoad moved stored' (by decide)).trans extraK.gs.2⟩
                obtain ⟨imgZ, gsZ⟩ := imageGsAfterRead ok frame80 ownFp dstApart imgY gsY
                -- `entryBytes` at `z`
                have entryBytesZ : BytesKept s₀.external z.machine.external H₀.allocs := by
                  intro r hr idx hidx
                  have ownR : r ∈ J.allocs := extraK.entryAllocs r hr
                  have neFpR : r.1 ≠ fp := fun eq => extraK.fpNotEntry r.2 (eq ▸ hr)
                  have scoNotEntry : ∀ n, (head.tables.scores, n) ∉ H₀.allocs := by
                    have h := extraK.scoresNotEntry
                    have eqS : memLoad k (base + 368 + 8) 64 = head.tables.scores := by
                      rw [timersMemLoadEq times, xm]; exact head.objectAtEntry ▸ head.objectWords.scores
                    rw [show reg s₀ .rsp + 8 + 368 + 8 = base + 368 + 8 from rfl, eqS] at h
                    exact h hScores
                  have neScoR : r.1 ≠ head.tables.scores := fun eq => scoNotEntry r.2 (eq ▸ hr)
                  have rdR := (FileHeap.allocationAccess frame80.heap.inv ownR).1
                  have rdScoY := (FileHeap.allocationAccess frame80.heap.inv ownSco).1
                  have djRS := FileHeap.allocationApart frame80.heap.inv ownR ownSco neScoR
                  have keptYZ := allocBytesAfterRead ok frame80 ownFp ownR neFpR (fun idx' hidx' => by
                    have posB := toNat_add_ofNat rdR.1 hidx'
                    have subB : Within (r.1 + BitVec.ofNat 64 idx', 1) r := by
                      unfold Within; dsimp only at posB ⊢; rw [posB]; omega
                    exact frame80.heap.window.injective.apart (by rw [posB]; have := rdR.1; omega)
                      (Nat.le_trans withinSco.2 rdScoY.1) (NumDisjoint.within subB withinSco djRS))
                  exact (keptYZ r List.mem_cons_self idx hidx).trans
                    ((pushAllocBytes moved stored' ownR r List.mem_cons_self idx hidx).trans (extraK.entryBytes r hr idx hidx))
                have extraZ : LoopExtra l entry H₀ dsZ J z.machine fp i :=
                  ⟨ok.physical, ok.amortized, by rw [ok.space, frPush.space]; exact extraK.zero,
                   extraK.fpNotEntry,
                   by simpa only [base, S, s₀, objZ.vocab] using (by
                      have h := extraK.vocabNotEntry
                      have eqV : memLoad k (base + 368) 64 = head.tables.vocab := by
                        rw [timersMemLoadEq times, xm]; exact head.objectAtEntry ▸ head.objectWords.vocab
                      simpa only [base, S, s₀, eqV] using h),
                   by simpa only [base, S, s₀, objZ.scores] using (by
                      have h := extraK.scoresNotEntry
                      have eqS : memLoad k (base + 368 + 8) 64 = head.tables.scores := by
                        rw [timersMemLoadEq times, xm]; exact head.objectAtEntry ▸ head.objectWords.scores
                      simpa only [base, S, s₀, eqS] using h),
                   imgZ, ok.mxcsr, extraK.entryAllocs, entryBytesZ, gsZ⟩
                -- `score` at `z`: assembled from the 4 bytes read at `tables.score i`
                have scoreZ : memLoad z.machine.external (head.tables.score i) 32 = Build.scoreAt i := by
                  have fit4 : Build.filePos i + 4 ≤ Spec.Llama2c.tokBytes.size := by
                    have bound : Build.filePos i + 8 + Build.bytesAt i ≤ Spec.Llama2c.tokBytes.size := valid.fits; omega
                  exact File.loadedWord (d := Spec.Llama2c.tokBytes) (p := Build.filePos i) fit4
                    (fun t ht => by simpa only [dstEq] using ok.fullBytes t ht)
                -- `Records` at `z` (for `i > 0`, prior records are untouched!)
                have recsZ : i = 0 ∨ Llama2c.BuildTokenizer.Records head.tables J z.machine.external i := by
                  rcases head.records with rfl | recs0
                  · exact .inl rfl
                  · right
                    have ownVoc := recs0.vocab
                    have vocNeFp := allocNeOfSizeNe frame80.heap.inv ownVoc ownFp (by decide) (by decide) (by decide)
                    have vocNeSco := allocNeOfSizeNe frame80.heap.inv ownVoc ownSco (by decide) (by decide) (by decide)
                    have rdVocY := (FileHeap.allocationAccess frame80.heap.inv ownVoc).1
                    have rdScoY := (FileHeap.allocationAccess frame80.heap.inv ownSco).1
                    have injY := frame80.heap.window.injective
                    have vocKeptYZ := allocBytesAfterRead ok frame80 ownFp ownVoc vocNeFp (fun idx' hidx' => by
                      have posB := toNat_add_ofNat rdVocY.1 hidx'
                      have subB : Within (head.tables.vocab + BitVec.ofNat 64 idx', 1) (head.tables.vocab, 256000) := by
                        unfold Within; dsimp only at posB ⊢; rw [posB]; omega
                      exact injY.apart (by rw [posB]; have := rdVocY.1; omega)
                        (Nat.le_trans withinSco.2 rdScoY.1)
                        (NumDisjoint.within subB withinSco (FileHeap.allocationApart frame80.heap.inv ownVoc ownSco vocNeSco)))
                    have ptrStable (m' : Nat) (hm' : m' < i) :
                        head.tables.ptr z.machine.external m' = head.tables.ptr s.external m' := by
                      unfold Llama2c.BuildTokenizer.Tables.ptr Llama2c.BuildTokenizer.Tables.cell
                      have h1 : memLoad z.machine.external (head.tables.vocab + BitVec.ofNat 64 (8 * m')) 64 =
                          memLoad y.machine.external (head.tables.vocab + BitVec.ofNat 64 (8 * m')) 64 :=
                        FileHeap.fieldKept vocKeptYZ List.mem_cons_self (by omega)
                      have h2 : memLoad y.machine.external (head.tables.vocab + BitVec.ofNat 64 (8 * m')) 64 =
                          memLoad k (head.tables.vocab + BitVec.ofNat 64 (8 * m')) 64 :=
                        FileHeap.fieldKept (pushAllocBytes moved stored' ownVoc) List.mem_cons_self (by omega)
                      exact h1.trans (h2.trans (by rw [timersMemLoadEq times, xm]))
                    refine ⟨recs0.bound, ownVoc, ownSco, fun m' hm' => ?_, fun a ha b' hb' ne => by
                      rw [ptrStable a ha, ptrStable b' hb']; exact recs0.distinct a ha b' hb' ne⟩
                    have e0 := recs0.entries m' hm'
                    have ownM : (head.tables.ptr s.external m', (Calls.Tokenizer.piece m').length + 1) ∈ J.allocs := e0.owned
                    have lenM : (Calls.Tokenizer.piece m').length ≤ 27 := (Calls.Tokenizer.pieceSize m' (by omega)).2.1
                    have mNeFp := allocNeOfSizeNe frame80.heap.inv ownM ownFp (by omega) (by decide) (by omega)
                    have mNeSco := allocNeOfSizeNe frame80.heap.inv ownM ownSco (by omega) (by decide) (by omega)
                    have rdMY := (FileHeap.allocationAccess frame80.heap.inv ownM).1
                    have mKeptYZ := allocBytesAfterRead ok frame80 ownFp ownM mNeFp (fun idx' hidx' => by
                      have posB := toNat_add_ofNat rdMY.1 hidx'
                      have subB : Within (head.tables.ptr s.external m' + BitVec.ofNat 64 idx', 1)
                          (head.tables.ptr s.external m', (Calls.Tokenizer.piece m').length + 1) := by
                        unfold Within; dsimp only at posB ⊢; rw [posB]; omega
                      exact injY.apart (by rw [posB]; have := rdMY.1; omega)
                        (Nat.le_trans withinSco.2 rdScoY.1)
                        (NumDisjoint.within subB withinSco (FileHeap.allocationApart frame80.heap.inv ownM ownSco mNeSco)))
                    have strZ : ProvableZdr.Llama2c.CString z.machine.external (head.tables.ptr s.external m')
                        (Calls.Tokenizer.piece m') := by
                      refine ⟨e0.string.1, (FileHeap.allocationAccess ok.frame.heap.inv ownM).1, fun j' hj' => ?_⟩
                      have hjLt : j' < (Calls.Tokenizer.piece m').length + 1 := by simpa using hj'
                      have h1 : memLoad z.machine.external (head.tables.ptr s.external m' + BitVec.ofNat 64 j') 8 =
                          memLoad y.machine.external (head.tables.ptr s.external m' + BitVec.ofNat 64 j') 8 :=
                        FileHeap.fieldKept mKeptYZ List.mem_cons_self (by omega)
                      have h2 : memLoad y.machine.external (head.tables.ptr s.external m' + BitVec.ofNat 64 j') 8 =
                          memLoad k (head.tables.ptr s.external m' + BitVec.ofNat 64 j') 8 :=
                        FileHeap.fieldKept (pushAllocBytes moved stored' ownM) List.mem_cons_self (by omega)
                      exact h1.trans (h2.trans (by rw [timersMemLoadEq times, xm]; exact e0.string.2.2 j' hj'))
                    have scoM : memLoad z.machine.external (head.tables.score m') 32 = Build.scoreAt m' := by
                      have h1 : memLoad z.machine.external (head.tables.score m') 32 =
                          memLoad y.machine.external (head.tables.score m') 32 := by
                        apply memLoad_congr; intro idx' hidx'
                        have posM := toNat_add_ofNat rdScoY.1 (i := 4 * m') (by omega : 4 * m' < 128000)
                        have eqM : head.tables.score m' + BitVec.ofNat 64 idx' =
                            head.tables.scores + BitVec.ofNat 64 (4 * m' + idx') := by
                          unfold Llama2c.BuildTokenizer.Tables.score; rw [BitVec.ofNat_add, BitVec.add_assoc]
                        rw [eqM]
                        have posB := toNat_add_ofNat rdScoY.1 (i := 4 * m' + idx') (by omega)
                        have subB : Within (head.tables.scores + BitVec.ofNat 64 (4 * m' + idx'), 1)
                            (head.tables.scores, 128000) := by unfold Within; dsimp only at posB ⊢; rw [posB]; omega
                        have apD : Apart y.machine.external (head.tables.scores + BitVec.ofNat 64 (4 * m' + idx')) 1 (Build.Field.score.dst v k) 4 := by
                          rw [dstEq]
                          exact injY.apart (by rw [posB]; have := rdScoY.1; omega)
                            (by rw [scoAddr]; have := rdScoY.1; omega) (.inl (by dsimp only; rw [posB, scoAddr]; omega))
                        have rdFpY := (FileHeap.allocationAccess frame80.heap.inv ownFp).1
                        have apFp : Apart y.machine.external _ 1 fp allocationBytes :=
                          injY.apart (by rw [posB]; have := rdScoY.1; omega) rdFpY.1
                            (NumDisjoint.within subB ⟨Nat.le_refl _, Nat.le_refl _⟩
                              (FileHeap.allocationApart frame80.heap.inv ownSco ownFp scoNeFp))
                        have apErrno : Apart y.machine.external _ 1 0x4180ac 4 :=
                          injY.apart (by rw [posB]; have := rdScoY.1; omega) (by decide)
                            (NumDisjoint.within subB ⟨Nat.le_refl _, Nat.le_refl _⟩
                              (alloc_foreign frame80.heap.inv ownSco (dataForeign (by decide) (by decide))))
                        have djSt : NumDisjoint (head.tables.scores, 128000) (root - 32712, 32712 + 56) :=
                          alloc_foreign frame80.heap.inv ownSco frame80.layout.stackForeign
                        have pos80 : (root - BitVec.ofNat 64 1056).toNat = root.toNat - 1056 := frame80.heap.window.at_ (k := 1056) (by decide)
                        have eq80 : S - 80 = root - BitVec.ofNat 64 1056 := by dsimp [root, base]; bv_omega
                        have posLow : (root - 32712).toNat = root.toNat - 32712 := frame80.heap.window.at_ (k := 32712) (Nat.le_refl _)
                        have lowW := frame80.heap.window.low
                        have hSt : (S - 80).toNat ≤ (head.tables.scores + BitVec.ofNat 64 (4 * m' + idx')).toNat ∨
                            (head.tables.scores + BitVec.ofNat 64 (4 * m' + idx')).toNat < root.toNat - 32712 := by
                          rcases djSt with l1 | r1
                          · exact .inr (by dsimp only at l1; rw [posLow] at l1; rw [posB]; omega)
                          · exact .inl (by dsimp only at r1; rw [posLow] at r1; rw [eq80, pos80, posB]; omega)
                        exact ok.keptByte _ (by rw [posB]; have := rdScoY.1; omega) apD apFp apErrno hSt
                      have h2 : memLoad y.machine.external (head.tables.score m') 32 =
                          memLoad k (head.tables.score m') 32 :=
                        FileHeap.fieldKept (pushAllocBytes moved stored' ownSco) List.mem_cons_self (by omega)
                      exact h1.trans (h2.trans (by rw [timersMemLoadEq times, xm]; exact e0.score))
                    exact ⟨ptrStable m' hm' ▸ ownM, ptrStable m' hm' ▸ strZ, scoM⟩
                -- `separate` at `z`
                have sepZ : ∀ j < 26,
                    let q := transformerField z.machine.external (S + 8 + 80) j
                    q ≠ 0 → q ≠ head.tables.vocab ∧ q ≠ head.tables.scores ∧
                      ∀ k' < i, q ≠ head.tables.ptr z.machine.external k' := by
                  intro j hj
                  have tfEq : transformerField z.machine.external (S + 8 + 80) j =
                      transformerField s.external (S + 8 + 80) j := by
                    have h1 := transformerFieldKept ok.frame.kept hj
                    have h2 := transformerFieldKept head.frame.kept hj
                    exact h1.trans h2.symm
                  simp only [tfEq]
                  intro nz
                  have orig := head.separate j hj
                  rw [head.stackAtEntry] at orig
                  obtain ⟨nv, ns, prev⟩ := orig nz
                  refine ⟨nv, ns, fun k' hk' => ?_⟩
                  rcases head.records with rfl | recs0
                  · omega
                  · have ownVoc := recs0.vocab
                    have vocNeFp := allocNeOfSizeNe frame80.heap.inv ownVoc ownFp (by decide) (by decide) (by decide)
                    have vocNeSco := allocNeOfSizeNe frame80.heap.inv ownVoc ownSco (by decide) (by decide) (by decide)
                    have rdVocY := (FileHeap.allocationAccess frame80.heap.inv ownVoc).1
                    have rdScoY := (FileHeap.allocationAccess frame80.heap.inv ownSco).1
                    have vocKeptYZ := allocBytesAfterRead ok frame80 ownFp ownVoc vocNeFp (fun idx' hidx' => by
                      have posB := toNat_add_ofNat rdVocY.1 hidx'
                      have subB : Within (head.tables.vocab + BitVec.ofNat 64 idx', 1) (head.tables.vocab, 256000) := by
                        unfold Within; dsimp only at posB ⊢; rw [posB]; omega
                      exact frame80.heap.window.injective.apart (by rw [posB]; have := rdVocY.1; omega)
                        (Nat.le_trans withinSco.2 rdScoY.1)
                        (NumDisjoint.within subB withinSco (FileHeap.allocationApart frame80.heap.inv ownVoc ownSco vocNeSco)))
                    have ptrEq : head.tables.ptr z.machine.external k' = head.tables.ptr s.external k' := by
                      unfold Llama2c.BuildTokenizer.Tables.ptr Llama2c.BuildTokenizer.Tables.cell
                      exact (FileHeap.fieldKept vocKeptYZ List.mem_cons_self (by omega)).trans
                        ((FileHeap.fieldKept (pushAllocBytes moved stored' ownVoc) List.mem_cons_self (by omega)).trans
                          (by change memLoad k _ 64 = _; rw [timersMemLoadEq times, xm]))
                    rw [ptrEq]; exact prev k' hk'
                exact next ⟨lt, ok.exhausted, ok.state, ok.agrees, ok.running, ok.only, ok.regs, ok.frame,
                  ok.heap, head.account, ok.file, extraZ, ⟨head.tableAlloc.1, ownSco⟩, recsZ, sepZ, objZ,
                  scoreZ, head.pipe⟩))
        exact indexedToCutWeaken callRes (by dsimp only [B]; omega))
  exact indexedToCutWeaken (xm ▸ walked) (by
    have armed : armedCount s.external ≤ armedCount l.initial.external := head.frame.kernel.armedBound
    unfold scoreReadCost; dsimp only [B]; omega)

/-! ### Stage 2: `lengthReadStage` (`ScorePhase i` → `LengthPhase i`) -/

/-- Launch-uniform budget of Stage 2 (`lengthRead`). -/
noncomputable def lengthReadCost (l : Launch) (regularBudget : Nat) : Nat :=
  ((shortReadBudget + armedCount l.initial.external) + (2 + armedCount l.initial.external) + regularBudget) +
    (callLength .length + armedCount l.initial.external)

set_option maxHeartbeats 4000000 in
/-- **Stage 2 (`lengthRead`).** From `ScorePhase` at block 14 (`0x404463`), read
    4 bytes into stack Mallocng.scratch `S - 60 = rsp + 12`, run `guardWalk .length`,
    route short reads to `shortReadExitOfCut`, and deliver `LengthPhase` at block 16
    (`0x404480`). -/
theorem lengthReadStage {regularBudget nullBudget l entry H₀ ds J x tables fp i v b}
    (cut : CutState l .tokenizer entry H₀)
    (seam : LoopReadSeam regularBudget nullBudget l entry H₀)
    (phase : ScorePhase l entry H₀ ds J x tables fp i v)
    (next : ∀ {ds' J' x' v'}, LengthPhase l entry H₀ ds' J' x' tables fp i v' →
      TokCont l entry ds' x'.machine b) :
    TokCont l entry ds x.machine (b + lengthReadCost l regularBudget) := by
  have inside := phase.inside
  have fileSize : 28 < allocationBytes := by decide
  let s₀ := atPrefix l entry
  let S := reg s₀ .rsp
  let base := S + 8
  let root := base + 968
  have v4 : Llama2c.word v 4 = S - 72 := by have := phase.regs.stack; rw [mainCaller_rsp] at this; dsimp only [S, s₀]; bv_omega
  have push0 : Writable image.code x.machine.external (Build.slot v) 8 := by
    change Writable image.code x.machine.external (Llama2c.word v 4 - 8) 8
    rw [v4, show S - 72 - 8 = root - BitVec.ofNat 64 1056 by dsimp [root, base]; bv_omega]
    exact phase.frame.heap.window.writeAt (k := 1056) (n := 8) (by decide) (by decide)
  have src0 : ReadSource l entry H₀ .length x v := ⟨⟨ds, J, phase.frame⟩, phase.extra.physical.safe, trivial, push0⟩
  have initJ : J.ctx.initDone ≠ 0 := by
    obtain ⟨_, ownFp, _, _⟩ := phase.file.stdio.heapFiles ⟨fp, .tokenizer⟩ List.mem_cons_self
    exact Llama2c.Calls.initOfAlloc phase.heap.inv ownFp
  have act0 : AtThread l.tid x (readThread .length v x.machine.external) := ⟨phase.agrees, phase.running⟩
  have v39 : mxcsrControlBits (v[39].get 32) =
      mxcsrControlBits ((argsOf (Machine.ThreadContext.capture s₀))[39].get 32) := by
    have := blockValReg act0 39 (by decide) (liveB14Reg 39 (by decide))
    rw [← this]; exact phase.extra.mxcsr
  let B := (b + (shortReadBudget + armedCount l.initial.external) + (2 + armedCount l.initial.external)) + regularBudget
  have walked := readWalk (f := .length) (entry := entry) src0 phase.exhausted phase.state phase.agrees phase.running phase.only (b := B)
    (fun {now y th} hpos agY runY onlyY pcY => by
      obtain ⟨p, k, w, rfl, outside, stateY, times, args, stored, rfl, entered, activeY, onlyY'⟩ :=
        hpos.atEntry src0 runY pcY
      obtain ⟨frame80, heapY, physY⟩ := readCallState (f := .length) (v := v) cut phase.frame phase.heap
        phase.extra.physical initJ phase.agrees phase.running rfl times args outside stateY stored activeY
      obtain ⟨moved, _⟩ := phase.frame.timers phase.extra.physical.safe times
      have slotEq : Build.slot v = S - 80 := by change Llama2c.word v 4 - 8 = _; rw [v4]; bv_omega
      have stored' : y.machine.external = memStore k (S - 80) Build.Field.length.pc := by
        rw [stored, ← slotEq]; rfl
      have wrPushK : Writable Img.code k (S - 80) 8 := by
        rw [show S - 80 = root - BitVec.ofNat 64 1056 by dsimp [root, base]; bv_omega]
        exact moved.heap.window.writeAt (k := 1056) (n := 8) (by decide) (by decide)
      have retWordY : memLoad y.machine.external (S - 80) 64 = Build.Field.length.pc := by
        rw [stored']; exact memLoad_memStore_kernel Img.code k (S - 80) (by decide) (by decide) _ wrPushK
      have frPush : KeptBytes k y.machine.external [(S - 80, 8)] := stored' ▸ KeptBytes.store _ _ _
      have fileK : FileStateAt l J {x.machine with external := k} fp (Build.filePos i + 4) := phase.file.timers times
      obtain ⟨_, ownFp, _, _⟩ := fileK.stdio.heapFiles ⟨fp, .tokenizer⟩ List.mem_cons_self
      have fileY : FileStateAt l J y.machine fp (Build.filePos i + 4) :=
        fileStateAt_of_kept moved.heap.inv frPush
          (fun _ hi => pushStaticLoad moved stored' (Nat.le_trans hi (by decide)))
          (pushAllocBytes moved stored' ownFp) physY.pipe fileK
      have closedStart := phase.frame.outside cut.closed
      have gap0 := OrdinaryTravel.noReturn outside.noEntry closedStart.noCrossing
      have amortY : AmortizedReceipts l (ds ++ p) i := phase.extra.amortized.travel gap0
      have dstEq : Build.Field.length.dst v k = S - 60 := by
        change Llama2c.word v 4 + 12 = S - 60; rw [v4]; bv_omega
      have valid := Calls.Tokenizer.Frozen.entries.atCursor phase.inside
      have fits : Build.filePos i + 4 + 4 ≤ Spec.Llama2c.tokLen := by
        have bound : Build.filePos i + 8 + Build.bytesAt i ≤ Spec.Llama2c.tokBytes.size := valid.fits
        have hsz : Spec.Llama2c.tokBytes.size = Spec.Llama2c.tokLen := by decide +kernel
        omega
      exact seam.regularRead (.inr (.inl rfl)) (by change 0 < 4; decide) (by change 4 ≤ 27; decide) fits
        (.inr ⟨rfl, dstEq, rfl⟩)
        phase.regs.file slotEq phase.regs.fs phase.regs.df retWordY
        frame80 heapY physY fileY args stored outside.exhausted stateY agY runY onlyY'
        (b := b + (shortReadBudget + armedCount l.initial.external) + (2 + armedCount l.initial.external))
        (fun {ds1 y1 out} post =>
          afterRegularRead (.inr (.inl rfl)) cut initJ phase.regs v39 frame80 heapY fileY
            (.inr ⟨dstEq, rfl⟩) amortY args post
            (fun {dsZ z w2} ok => by
              have extraK := phase.extra.timers times
              have dstApart : (∃ a n, (a, n) ∈ J.allocs ∧ Within (Build.Field.length.dst v k, (Build.Field.length.size v).toNat) (a, n)) ∨
                  (Build.Field.length.dst v k = S - 60 ∧ (Build.Field.length.size v).toNat = 4) :=
                .inr ⟨dstEq, rfl⟩
              -- Every live allocation `(q, m)` disjoint from `fp` is disjoint from stack `S - 60`, so preserved!
              have allocApartStack {q : Ptr} {m : Nat} (ownQ : (q, m) ∈ J.allocs) (idx' : Nat) (hidx' : idx' < m) :
                  Apart y.machine.external (q + BitVec.ofNat 64 idx') 1 (Build.Field.length.dst v k) 4 := by
                have rdQ := (FileHeap.allocationAccess frame80.heap.inv ownQ).1
                have posB := toNat_add_ofNat rdQ.1 hidx'
                have subB : Within (q + BitVec.ofNat 64 idx', 1) (q, m) := by unfold Within; dsimp only at posB ⊢; rw [posB]; omega
                have eq60 : S - 60 = root - BitVec.ofNat 64 1036 := by dsimp [root, base]; bv_omega
                have rd60 := frame80.heap.window.readAt (k := 1036) (n := 4) (by decide) (by decide)
                have sub60 : Within (S - 60, 4) (root - 32712, 32712 + 56) := Llama2c.Calls.HeapHere.within frame80.heap.window
                  ⟨1036, by decide, by change 4 ≤ 1036 + 56; decide, eq60⟩
                rw [dstEq]
                exact frame80.heap.window.injective.apart (by rw [posB]; have := rdQ.1; omega) (eq60 ▸ rd60.1)
                  (NumDisjoint.within subB sub60 (alloc_foreign frame80.heap.inv ownQ frame80.layout.stackForeign))
              -- `Object`, `StdioImageFacts`, `gs` at `z`
              have objY : Build.Object y.machine.external (base + 368) tables := by
                have objK : Build.Object k (base + 368) tables :=
                  ⟨readableTimers phase.objectWords.read times, (timersMemLoadEq times _ _).trans phase.objectWords.vocab,
                    (timersMemLoadEq times _ _).trans phase.objectWords.scores, (timersMemLoadEq times _ _).trans phase.objectWords.sorted,
                    (timersMemLoadEq times _ _).trans phase.objectWords.count, (timersMemLoadEq times _ _).trans phase.objectWords.maximum,
                    fun c => ⟨(timersMemLoadEq times _ _).trans (phase.objectWords.byte c).1,
                      (timersMemLoadEq times _ _).trans (phase.objectWords.byte c).2⟩⟩
                have objLd {off bits : Nat} (fit : off + bits / 8 ≤ 544) :
                    memLoad y.machine.external (base + 368 + BitVec.ofNat 64 off) bits =
                      memLoad k (base + 368 + BitVec.ofNat 64 off) bits := by
                  have eqA : base + 368 + BitVec.ofNat 64 off = root - BitVec.ofNat 64 (600 - off) := by
                    dsimp [root, base]
                    have h600 : (600 : Nat) = off + (600 - off) := by omega
                    have hbv : (BitVec.ofNat 64 600 : BitVec 64) = BitVec.ofNat 64 off + BitVec.ofNat 64 (600 - off) := by
                      rw [← BitVec.ofNat_add, ← h600]
                    bv_omega
                  rw [eqA]; exact pushStackLoad moved stored' (by omega) (by omega)
                refine ⟨frPush.readable objK.read,
                  by simpa using (objLd (off := 0) (bits := 64) (by decide)).trans (by simpa using objK.vocab),
                  (objLd (off := 8) (bits := 64) (by decide)).trans objK.scores,
                  (objLd (off := 16) (bits := 64) (by decide)).trans objK.sorted,
                  (objLd (off := 24) (bits := 32) (by decide)).trans objK.count,
                  (objLd (off := 28) (bits := 32) (by decide)).trans objK.maximum,
                  fun c => ?_⟩
                have hc : 2 * c.toNat + 32 + 1 < 544 := by have := c.toNat_lt; omega
                have e1 : base + 368 + BitVec.ofNat 64 (2 * c.toNat) + 32 =
                    base + 368 + BitVec.ofNat 64 (2 * c.toNat + 32) := by rw [BitVec.ofNat_add]; bv_omega
                have e2 : base + 368 + BitVec.ofNat 64 (2 * c.toNat) + 32 + 1 =
                    base + 368 + BitVec.ofNat 64 (2 * c.toNat + 33) := by rw [BitVec.ofNat_add]; bv_omega
                exact ⟨by rw [e1]; exact (objLd (off := 2 * c.toNat + 32) (bits := 8) (by omega)).trans (by rw [← e1]; exact (objK.byte c).1),
                  by rw [e2]; exact (objLd (off := 2 * c.toNat + 33) (bits := 8) (by omega)).trans (by rw [← e2]; exact (objK.byte c).2)⟩
              have objZ := objectAfterRead ok frame80 ownFp dstApart objY
              have imgY : StdioImageFacts l y.machine := by
                obtain ⟨_, eqFr⟩ := frPush.eq
                refine ⟨⟨fun q n lo hi => frPush.readable (extraK.stdioImage.1.access q n lo hi),
                    fun q lo hi => by
                      have h8 := pushStaticLoad moved stored' (p := q) (bits := 8) (Nat.le_trans hi (by decide))
                      have hb : memByte y.machine.external q = memByte k q := by
                        have := congrArg BitVec.toNat h8; simp [memLoad] at this; exact UInt8.toNat_inj.mp this
                      exact hb.trans (extraK.stdioImage.1.byte q lo hi),
                    frame80.heap.window.injective⟩,
                  (pushStaticLoad moved stored' (by decide)).trans extraK.stdioImage.2.1,
                  fun eof => by
                    have eofK : (Musl.Stdio.field k Musl.Stdio.stdin 0 32 &&& 16) ≠ 0 := by
                      unfold Musl.Stdio.field at eof ⊢; rwa [pushStaticLoad moved stored' (by decide)] at eof
                    have pEq : y.machine.external.pipes = k.pipes := by rw [eqFr]
                    have pbEq : Llama2c.pipeBytes y.machine l.ports.source =
                        Llama2c.pipeBytes {x.machine with external := k} l.ports.source := by
                      simp only [Llama2c.pipeBytes, KernelData.pipe?, pEq]
                    rw [pbEq]; exact extraK.stdioImage.2.2 eofK⟩
              have gsY : Readable y.machine.external 0x417324 4 ∧ memLoad y.machine.external 0x417324 32 = 64 :=
                ⟨frPush.readable extraK.gs.1, (pushStaticLoad moved stored' (by decide)).trans extraK.gs.2⟩
              obtain ⟨imgZ, gsZ⟩ := imageGsAfterRead ok frame80 ownFp dstApart imgY gsY
              have entryBytesZ : BytesKept s₀.external z.machine.external H₀.allocs := by
                intro r hr idx hidx
                have ownR := extraK.entryAllocs r hr
                have neFpR : r.1 ≠ fp := fun eq => extraK.fpNotEntry r.2 (eq ▸ hr)
                have keptYZ := allocBytesAfterRead ok frame80 ownFp ownR neFpR (allocApartStack ownR)
                exact (keptYZ r List.mem_cons_self idx hidx).trans
                  ((pushAllocBytes moved stored' ownR r List.mem_cons_self idx hidx).trans (extraK.entryBytes r hr idx hidx))
              have extraZ : LoopExtra l entry H₀ dsZ J z.machine fp i :=
                ⟨ok.physical, ok.amortized, by rw [ok.space, frPush.space]; exact extraK.zero,
                 extraK.fpNotEntry,
                 by simpa only [base, S, s₀, objZ.vocab] using (by
                    have h := extraK.vocabNotEntry
                    have eqV : memLoad k (base + 368) 64 = tables.vocab :=
                      (timersMemLoadEq times _ _).trans phase.objectWords.vocab
                    simpa only [base, S, s₀, eqV] using h),
                 by simpa only [base, S, s₀, objZ.scores] using (by
                    have h := extraK.scoresNotEntry
                    have eqS : memLoad k (base + 368 + 8) 64 = tables.scores :=
                      (timersMemLoadEq times _ _).trans phase.objectWords.scores
                    simpa only [base, S, s₀, eqS] using h),
                 imgZ, ok.mxcsr, extraK.entryAllocs, entryBytesZ, gsZ⟩
              -- `score` at `z` (preserved because `tables.scores` is heap, disjoint from stack `S - 60`!)
              have ownSco := phase.tableAlloc.2
              have scoNeFp := allocNeOfSizeNe frame80.heap.inv ownSco ownFp (by decide) (by decide) (by decide)
              have scoKeptYZ := allocBytesAfterRead ok frame80 ownFp ownSco scoNeFp (allocApartStack ownSco)
              have scoreZ : memLoad z.machine.external (tables.score i) 32 = Build.scoreAt i := by
                have h1 : memLoad z.machine.external (tables.score i) 32 = memLoad y.machine.external (tables.score i) 32 :=
                  FileHeap.fieldKept scoKeptYZ List.mem_cons_self (by have := phase.inside; omega)
                have h2 : memLoad y.machine.external (tables.score i) 32 = memLoad k (tables.score i) 32 :=
                  FileHeap.fieldKept (pushAllocBytes moved stored' ownSco) List.mem_cons_self (by have := phase.inside; omega)
                exact h1.trans (h2.trans ((timersMemLoadEq times _ _).trans phase.score))
              -- `length` at `z`: assembled from the 4 bytes read at `S - 60`
              have lengthZ : Build.recordLen w2 z.machine.external = BitVec.ofNat 32 (Build.bytesAt i) := by
                have w2_4 : Llama2c.word w2 4 + 12 = S - 60 := by
                  have := ok.regs.stack; rw [mainCaller_rsp] at this; dsimp only [S, s₀]; bv_omega
                unfold Build.recordLen; rw [w2_4]
                have fit4 : Build.filePos i + 4 + 4 ≤ Spec.Llama2c.tokBytes.size := by
                  have bound : Build.filePos i + 8 + Build.bytesAt i ≤ Spec.Llama2c.tokBytes.size := valid.fits; omega
                exact File.loadedWord (d := Spec.Llama2c.tokBytes) (p := Build.filePos i + 4) fit4
                  (fun t ht => by simpa only [dstEq] using ok.fullBytes t ht)
              -- `Records` and `separate` at `z`
              have recsZ : i = 0 ∨ Llama2c.BuildTokenizer.Records tables J z.machine.external i := by
                rcases phase.records with rfl | recs0
                · exact .inl rfl
                · right
                  have ownVoc := recs0.vocab
                  have vocNeFp := allocNeOfSizeNe frame80.heap.inv ownVoc ownFp (by decide) (by decide) (by decide)
                  have vocKeptYZ := allocBytesAfterRead ok frame80 ownFp ownVoc vocNeFp (allocApartStack ownVoc)
                  have ptrStable (m' : Nat) (hm' : m' < i) :
                      tables.ptr z.machine.external m' = tables.ptr x.machine.external m' := by
                    unfold Llama2c.BuildTokenizer.Tables.ptr Llama2c.BuildTokenizer.Tables.cell
                    exact (FileHeap.fieldKept vocKeptYZ List.mem_cons_self (by omega)).trans
                      ((FileHeap.fieldKept (pushAllocBytes moved stored' ownVoc) List.mem_cons_self (by omega)).trans
                        (timersMemLoadEq times _ _))
                  refine ⟨recs0.bound, ownVoc, ownSco, fun m' hm' => ?_, fun a ha b' hb' ne => by
                    rw [ptrStable a ha, ptrStable b' hb']; exact recs0.distinct a ha b' hb' ne⟩
                  have e0 := recs0.entries m' hm'
                  have ownM := e0.owned
                  have lenM : (Calls.Tokenizer.piece m').length ≤ 27 := (Calls.Tokenizer.pieceSize m' (by omega)).2.1
                  have mNeFp := allocNeOfSizeNe frame80.heap.inv ownM ownFp (by omega) (by decide) (by omega)
                  have mKeptYZ := allocBytesAfterRead ok frame80 ownFp ownM mNeFp (allocApartStack ownM)
                  have strZ : ProvableZdr.Llama2c.CString z.machine.external (tables.ptr x.machine.external m')
                      (Calls.Tokenizer.piece m') := by
                    refine ⟨e0.string.1, (FileHeap.allocationAccess ok.frame.heap.inv ownM).1, fun j' hj' => ?_⟩
                    have hjLt : j' < (Calls.Tokenizer.piece m').length + 1 := by simpa using hj'
                    exact (FileHeap.fieldKept mKeptYZ List.mem_cons_self (by omega)).trans
                      ((FileHeap.fieldKept (pushAllocBytes moved stored' ownM) List.mem_cons_self (by omega)).trans
                        ((timersMemLoadEq times _ _).trans (e0.string.2.2 j' hj')))
                  have scoM : memLoad z.machine.external (tables.score m') 32 = Build.scoreAt m' :=
                    (FileHeap.fieldKept scoKeptYZ List.mem_cons_self (by omega)).trans
                      ((FileHeap.fieldKept (pushAllocBytes moved stored' ownSco) List.mem_cons_self (by omega)).trans
                        ((timersMemLoadEq times _ _).trans e0.score))
                  exact ⟨ptrStable m' hm' ▸ ownM, ptrStable m' hm' ▸ strZ, scoM⟩
              have sepZ : ∀ j < 26,
                  let q := transformerField z.machine.external (S + 8 + 80) j
                  q ≠ 0 → q ≠ tables.vocab ∧ q ≠ tables.scores ∧
                    ∀ k' < i, q ≠ tables.ptr z.machine.external k' := by
                intro j hj
                have tfEq : transformerField z.machine.external (S + 8 + 80) j =
                    transformerField x.machine.external (S + 8 + 80) j :=
                  (transformerFieldKept ok.frame.kept hj).trans (transformerFieldKept phase.frame.kept hj).symm
                simp only [tfEq]
                intro nz
                obtain ⟨nv, ns, prev⟩ := phase.separate j hj nz
                refine ⟨nv, ns, fun k' hk' => ?_⟩
                rcases phase.records with rfl | recs0
                · omega
                · have ownVoc := recs0.vocab
                  have vocNeFp := allocNeOfSizeNe frame80.heap.inv ownVoc ownFp (by decide) (by decide) (by decide)
                  have vocKeptYZ := allocBytesAfterRead ok frame80 ownFp ownVoc vocNeFp (allocApartStack ownVoc)
                  have ptrEq : tables.ptr z.machine.external k' = tables.ptr x.machine.external k' := by
                    unfold Llama2c.BuildTokenizer.Tables.ptr Llama2c.BuildTokenizer.Tables.cell
                    exact (FileHeap.fieldKept vocKeptYZ List.mem_cons_self (by omega)).trans
                      ((FileHeap.fieldKept (pushAllocBytes moved stored' ownVoc) List.mem_cons_self (by omega)).trans
                        (timersMemLoadEq times _ _))
                  rw [ptrEq]; exact prev k' hk'
              have file8 : FileStateAt l J z.machine fp (Build.filePos i + 8) := by
                simpa only [show (Build.Field.length.size v).toNat = 4 from rfl, Nat.add_assoc] using ok.file
              exact next ⟨phase.inside, ok.exhausted, ok.state, ok.agrees, ok.running, ok.only, ok.regs,
                ok.frame, ok.heap, phase.account, file8, extraZ, phase.tableAlloc, recsZ, sepZ, objZ,
                scoreZ, lengthZ, phase.pipe⟩)))
  exact indexedToCutWeaken walked (by have := phase.frame.kernel.armedBound; unfold lengthReadCost; dsimp only [B]; omega)

/-! ### Stage 4: `pieceReadStage` (`MallocPhase i` → `PiecePhase i`) -/

/-- Launch-uniform budget of Stage 4 (`pieceRead`). -/
noncomputable def pieceReadCost (l : Launch) (regularBudget nullBudget : Nat) : Nat :=
  max (8 + 2 * armedCount l.initial.external)
    (max nullBudget
      ((shortReadBudget + armedCount l.initial.external) + (2 + armedCount l.initial.external) + regularBudget) +
      (callLength .piece + armedCount l.initial.external))

set_option maxHeartbeats 6000000 in
/-- **Stage 4 (`pieceRead`).** From `MallocPhase` at block 17 (`0x404499`):
    - if `tables.vocab = 0`, `i = 0` and `r14 = 0`: close via `tableFaultWalk`
      at `0x4044a4`;
    - otherwise store `piecePtr` into `tables.cell i` and enter `fread`:
      - if `piecePtr = 0`: close via `seam.nullRead`;
      - if `piecePtr ≠ 0`: read `bytesAt i` bytes into `piecePtr` via
        `seam.regularRead`, run `guardWalk .piece`, route short reads to
        `shortReadExitOfCut`, and deliver `PiecePhase` at block 19 (`0x4044b5`). -/
theorem pieceReadStage {regularBudget nullBudget l entry H₀ ds J x tables fp i v b}
    (cut : CutState l .tokenizer entry H₀)
    (seam : LoopReadSeam regularBudget nullBudget l entry H₀)
    (phase : MallocPhase l entry H₀ ds J x tables fp i v)
    (next : ∀ {ds' J' x' v'}, PiecePhase l entry H₀ ds' J' x' tables fp i v' →
      TokCont l entry ds' x'.machine b) :
    TokCont l entry ds x.machine (b + pieceReadCost l regularBudget nullBudget) := by
  have inside := phase.inside
  have fileSize : 28 < allocationBytes := by decide
  let s₀ := atPrefix l entry
  let S := reg s₀ .rsp
  let base := S + 8
  let root := base + 968
  let slot := cut.extra.1
  have v4 : Llama2c.word v 4 = S - 72 := by have := phase.regs.stack; rw [mainCaller_rsp] at this; dsimp only [S, s₀]; bv_omega
  have v5 : Llama2c.word v 5 = base + 368 := by have := phase.regs.object; rw [mainCaller_rsp] at this; dsimp only [base, S, s₀]; bv_omega
  have r14Eq : Llama2c.word v 14 = tables.cell i := by
    rw [phase.r14]; unfold Build.recordSlot Llama2c.BuildTokenizer.Tables.cell
    rw [v5, phase.objectWords.vocab, phase.regs.offset, (Build.recordIndex phase.inside).1]
  by_cases hVoc : tables.vocab = 0
  · have iZero : i = 0 := by
      rcases phase.records with rfl | recs
      · rfl
      · exact (Free.alloc_nonzero phase.heap.inv recs.vocab hVoc).elim
    have r14Zero : Llama2c.word v 14 = 0 := by
      rw [r14Eq, iZero]; unfold Llama2c.BuildTokenizer.Tables.cell; rw [hVoc]; simp
    exact indexedToCutWeaken
      (tableFaultWalk phase.frame.kernel phase.physical r14Zero phase.zero
        phase.exhausted phase.state phase.agrees phase.running phase.only)
      (by unfold pieceReadCost; omega)
  · have ownVoc : (tables.vocab, 256000) ∈ J.allocs := phase.tableAlloc.1.resolve_left hVoc
    have recs0 : Llama2c.BuildTokenizer.Records tables J x.machine.external i := by
      rcases phase.records with rfl | r
      · exact ⟨by decide, ownVoc, phase.tableAlloc.2, fun _ h => by omega, fun _ h => by omega⟩
      · exact r
    have inv0 := phase.frame.heap.inv
    obtain ⟨rdVoc0, wrVoc0⟩ := FileHeap.allocationAccess inv0 ownVoc
    have cellPos0 : (tables.cell i).toNat = tables.vocab.toNat + 8 * i :=
      toNat_add_ofNat rdVoc0.1 (by have := phase.inside; omega : 8 * i < 256000)
    have room0 : Build.Field.piece.room v x.machine.external := by
      change Writable Img.code x.machine.external (Llama2c.word v 14) 8
      rw [r14Eq, ← phase.frame.layout.codeEq]
      exact wrVoc0.sub (by rw [cellPos0]; omega) (by rw [cellPos0]; omega)
    have push0 : Writable image.code x.machine.external (Build.slot v) 8 := by
      change Writable image.code x.machine.external (Llama2c.word v 4 - 8) 8
      rw [v4, show S - 72 - 8 = root - BitVec.ofNat 64 1056 by dsimp [root, base]; bv_omega]
      exact phase.frame.heap.window.writeAt (k := 1056) (n := 8) (by decide) (by decide)
    have src0 : ReadSource l entry H₀ .piece x v := ⟨⟨ds, J, phase.frame⟩, phase.physical.safe, room0, push0⟩
    have initJ : J.ctx.initDone ≠ 0 := Llama2c.Calls.initOfAlloc inv0 ownVoc
    have act0 : AtThread l.tid x (readThread .piece v x.machine.external) := ⟨phase.agrees, phase.running⟩
    have v39 : mxcsrControlBits (v[39].get 32) =
        mxcsrControlBits ((argsOf (Machine.ThreadContext.capture s₀))[39].get 32) := by
      have := blockValReg act0 39 (by decide) (liveB17Reg 39 (by decide))
      rw [← this]; exact phase.mxcsr
    have sizeVal : (Build.Field.piece.size v).toNat = Build.bytesAt i := by
      change (((Llama2c.word v 15).setWidth 32).signExtend 64).toNat = Build.bytesAt i
      rw [phase.r15, BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64), (Build.pieceSizeWord phase.inside).1,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      have := (Build.recordBytes phase.inside).2.1; omega
    let B := max nullBudget
      ((b + (shortReadBudget + armedCount l.initial.external) + (2 + armedCount l.initial.external)) + regularBudget)
    have walked := readWalk (f := .piece) (entry := entry) src0 phase.exhausted phase.state phase.agrees
      phase.running phase.only (b := B)
      (fun {now y th} hpos agY runY onlyY pcY => by
        obtain ⟨p, k, w, rfl, outside, stateY, times, args, stored, rfl, entered, activeY, onlyY'⟩ :=
          hpos.atEntry src0 runY pcY
        obtain ⟨moved, _⟩ := phase.frame.timers phase.physical.safe times
        have physG := PhysicalFacts.timers phase.physical times
        have invK := moved.heap.inv
        have injK := moved.heap.window.injective
        obtain ⟨rdVocK, wrVocK⟩ := FileHeap.allocationAccess invK ownVoc
        have cellPosK : (tables.cell i).toNat = tables.vocab.toNat + 8 * i :=
          toNat_add_ofNat rdVocK.1 (by have := phase.inside; omega : 8 * i < 256000)
        have subCell : Within (tables.cell i, 8) (tables.vocab, 256000) := by
          unfold Within; dsimp only; rw [cellPosK]; omega
        have wrCellK : Writable code k (tables.cell i) 8 :=
          moved.layout.codeEq ▸ wrVocK.sub subCell.1 subCell.2
        have slotEq : Build.slot v = S - 80 := by change Llama2c.word v 4 - 8 = _; rw [v4]; bv_omega
        let mid : KernelData := memStore k (tables.cell i) (Llama2c.word v 0)
        have midEq : Build.Field.piece.store v k = mid := by
          change memStore k (Llama2c.word v 14) (Llama2c.word v 0) = mid; rw [r14Eq]
        have stored' : y.machine.external = memStore mid (S - 80) Build.Field.piece.pc := by
          rw [stored, midEq, ← slotEq]
        have fr1 : KeptBytes k mid [(tables.cell i, 8)] := KeptBytes.store k (tables.cell i) (Llama2c.word v 0)
        have fr2 : KeptBytes mid y.machine.external [(S - 80, 8)] := stored' ▸ KeptBytes.store mid (S - 80) Build.Field.piece.pc
        have frBoth : KeptBytes k y.machine.external [(tables.cell i, 8), (S - 80, 8)] := fr1.trans fr2
        -- Step 1 (`k → mid`): construct `TokFrame 72` on `{x.machine with external := mid}`
        have apartCellForeign {q : Ptr} {n : Nat} (f : FileHeap.Foreign (heapEnv l) q n)
            (qLim : q.toNat + n ≤ Memory.userLimit) : Apart k q n (tables.cell i) 8 :=
          injK.apart qLim (Nat.le_trans subCell.2 rdVocK.1)
            (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ subCell (alloc_foreign invK ownVoc f).symm)
        have loadMidForeign {q : Ptr} {bits : Nat} (f : FileHeap.Foreign (heapEnv l) q (bits / 8))
            (qLim : q.toNat + bits / 8 ≤ Memory.userLimit) : memLoad mid q bits = memLoad k q bits :=
          fr1.load qLim (fun w' hw' => List.mem_singleton.mp hw' ▸ apartCellForeign f qLim)
        have midDataLoad {q : Ptr} {bits : Nat} (lo : 0x416fa0 ≤ q.toNat) (hi : q.toNat + bits / 8 ≤ 0x4181c0) :
            memLoad mid q bits = memLoad k q bits :=
          loadMidForeign (dataForeign lo hi) (Nat.le_trans hi (by decide))
        have tpF : FileHeap.Foreign (heapEnv l) 0x418078 8 := dataForeign (by decide) (by decide)
        have safeCell : HeapSafe J 0x418078 (tables.cell i, 8) :=
          allocSafe invK ownVoc subCell
            (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ subCell (alloc_foreign invK ownVoc tpF).symm)
            (Nat.le_trans subCell.2 rdVocK.1)
        have heapMid := moved.heap.keptSafe initJ fr1 (fun w' hw' => List.mem_singleton.mp hw' ▸ safeCell)
        have bankMid : BytesKept k mid (frameKeep s₀) := by
          intro r hr idx hidx
          have rdR := moved.heap.keepMapped r hr
          have offR := moved.heap.keepOff r hr
          have posB := toNat_add_ofNat rdR.1 (i := idx) (by omega)
          have limR := rdR.1
          apply fr1.bytes _ (by rw [posB]; omega)
          intro w' hw'; obtain rfl := List.mem_singleton.mp hw'
          obtain ⟨reg_, regMem, _, loR, hiR⟩ := FileHeap.allocationRegion invK ownVoc
          apply injK.apart (by rw [posB]; omega) (Nat.le_trans subCell.2 rdVocK.1)
          apply NumDisjoint.within ?_ ?_ (offR.1 reg_ regMem)
          · change r.1.toNat ≤ (r.1 + BitVec.ofNat 64 idx).toNat ∧
              (r.1 + BitVec.ofNat 64 idx).toNat + 1 ≤ r.1.toNat + max 1 r.2
            rw [posB]; omega
          · change reg_.base.toNat ≤ (tables.cell i).toNat ∧
              (tables.cell i).toNat + 8 ≤ reg_.base.toNat + reg_.len
            rw [cellPosK]; omega
        have midWinLoad {kOff bits : Nat} (hk : kOff ≤ 32712) (hfit : bits / 8 ≤ kOff + 56) :
            memLoad mid (root - BitVec.ofNat 64 kOff) bits = memLoad k (root - BitVec.ofNat 64 kOff) bits := by
          have inW : InWindow root 32712 56 (root - BitVec.ofNat 64 kOff, bits / 8) := ⟨kOff, hk, hfit, rfl⟩
          have rd := moved.heap.window.readAt hk hfit
          obtain ⟨area, harea, loA, hiA⟩ := moved.layout.stackForeign
          have subW := Llama2c.Calls.HeapHere.within moved.heap.window inW
          exact loadMidForeign ⟨area, harea, Nat.le_trans loA subW.1, Nat.le_trans subW.2 hiA⟩ rd.1
        have midSaved {d val : Nat} (small : d ≤ 48) (fits : val < 2 ^ 64)
            (old : Composition.Word {x.machine with external := k} (S - BitVec.ofNat 64 d) 8 val) :
            Composition.Word {x.machine with external := mid} (S - BitVec.ofNat 64 d) 8 val := by
          have addr : S - BitVec.ofNat 64 d = root - BitVec.ofNat 64 (976 + d) := by
            dsimp [root, base]; rw [BitVec.ofNat_add]; bv_omega
          rw [addr] at old ⊢
          have rd := moved.heap.window.readAt (k := 976 + d) (n := 8) (by omega) (by omega)
          have pos := moved.heap.window.at_ (k := 976 + d) (by omega)
          exact keepPhysicalWord fits rd (fr1.readable rd) (by rw [pos]; have := slot.top; omega)
            (midWinLoad (kOff := 976 + d) (bits := 64) (by omega) (by omega)) old
        obtain ⟨_, eqFr1⟩ := fr1.eq
        have frameMid : TokFrame l entry H₀ ds J {x.machine with external := mid} 72 := {
          rsp := moved.rsp
          rbp := moved.rbp
          saved := fun save mem => midSaved (by revert mem save; decide) (BitVec.isLt _) (moved.saved save mem)
          ret := by have := midSaved (d := 0) (val := 0x401220) (by decide) (by decide) (by simpa using moved.ret); simpa using this
          fs := moved.fs
          df := moved.df
          heap := heapMid
          layout := moved.layout
          kept := fun r hr idx hidx => (bankMid r hr idx hidx).trans (moved.kept r hr idx hidx)
          built := moved.built.stored bankMid fr1
          fresh := moved.fresh
          row := moved.row
          walk := moved.walk
          kernel := kernelOnMain moved.kernel (by rw [eqFr1]) fr1.nextPage
          reentry := by
            have h := moved.reentry.processor
            refine ⟨moved.reentry.cpl, moved.reentry.thread,
              ⟨h.efer, h.cr4, h.debug, h.aet, h.event, h.active, h.msr, ?_, h.cr0Value, h.cr4Value, h.supported⟩,
              { moved.reentry.syscall with }, ?_⟩
            · exact @DecoderFeatures.of_sameControls (LinuxUserProofs.Platform.Profile.bindings 0)
                KernelData {x.machine with external := k} {x.machine with external := mid}
                ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ h.features
            · intro img linked task cur
              have curK : k.currentTask? = some task := by change mid.currentTask? = _ at cur; rwa [eqFr1] at cur
              obtain ⟨sp, atSp, codeAt⟩ := moved.reentry.code img linked task curK
              have spK : Memory.space k = sp := by simp [Memory.space, KernelData.currentSpace?, curK, atSp]
              have spMid : Memory.space mid = sp := fr1.space.trans spK
              refine ⟨sp, ?_, fun q hq => ?_⟩
              · change mid.space? task.space = some sp; rw [eqFr1]; exact atSp
              obtain ⟨lo, mapping, found, perm, byte⟩ := codeAt q hq
              refine ⟨lo, mapping, found, perm, ?_⟩
              have keep := fr1.bytes q.1 lo (fun w hw => List.mem_singleton.mp hw ▸
                wrCellK.2.2 q (linked ▸ hq))
              rw [memByte_kernel _ _ lo, memByte_kernel _ _ lo, spMid, spK] at keep
              exact keep.trans byte
          shutdown := ⟨⟨fr1.readable moved.shutdown.fini.1, (midDataLoad (by decide) (by decide)).trans moved.shutdown.fini.2⟩,
            ⟨fr1.readable moved.shutdown.weak.1, (midDataLoad (by decide) (by decide)).trans moved.shutdown.weak.2⟩,
            ⟨fr1.readable moved.shutdown.lock.1, (midDataLoad (by decide) (by decide)).trans moved.shutdown.lock.2⟩,
            fr1.readable moved.shutdown.tid, fr1.readable moved.shutdown.flag⟩
          tid := (midDataLoad (by decide) (by decide)).trans moved.tid
          auxv := fun cold => absurd cold initJ
          beforeChat := moved.beforeChat.ofFields
            (midDataLoad (by decide) (by decide)) (midDataLoad (by decide) (by decide)) (midDataLoad (by decide) (by decide)) }
        -- Step 2 (`mid → y.machine.external`): call `TokFrame.push`!
        have yv (j : Nat) (hj : j < Reg.count) (m : j ∈ ([4, 5, 22, 53] : List Nat)) := freadVal activeY j hj m
        have xv (j : Nat) (hj : j < Reg.count) (m : j ∈ ([4, 5, 22, 53] : List Nat)) := readVal act0 j hj m
        have rspY : reg y.machine .rsp = reg {x.machine with external := mid} .rsp - 8 := by
          have rY := (argsOf_get64 _ 4 (by decide)).symm.trans (congrArg (Value.get 64) (yv 4 (by decide) (by decide)))
          have rX := (argsOf_get64 _ 4 (by decide)).symm.trans (congrArg (Value.get 64) (xv 4 (by decide) (by decide)))
          change reg y.machine .rsp = Llama2c.word w 4 at rY
          change reg x.machine .rsp = Llama2c.word v 4 at rX
          rw [rY, args.stack]; exact congrArg (· - 8) rX.symm
        have rbpY : reg y.machine .rbp = reg {x.machine with external := mid} .rbp := by
          have rY := (argsOf_get64 _ 5 (by decide)).symm.trans (congrArg (Value.get 64) (yv 5 (by decide) (by decide)))
          have rX := (argsOf_get64 _ 5 (by decide)).symm.trans (congrArg (Value.get 64) (xv 5 (by decide) (by decide)))
          change reg y.machine .rbp = reg x.machine .rbp
          exact rY.trans ((congrArg (Value.get 64) args.bp).trans rX.symm)
        have fsY : Llama2c.word (argsOf (Machine.ThreadContext.capture y.machine)) 53 =
            Llama2c.word (argsOf (Machine.ThreadContext.capture {x.machine with external := mid})) 53 := by
          have c := congrArg Prod.fst args.controls; simp only [savedControls] at c
          change Value.get 64 _ = Value.get 64 ((argsOf (Machine.ThreadContext.capture x.machine))[53])
          rw [yv 53 (by decide) (by decide), xv 53 (by decide) (by decide)]; exact c
        have dfY : (argsOf (Machine.ThreadContext.capture y.machine))[22].get 1 =
            (argsOf (Machine.ThreadContext.capture {x.machine with external := mid}))[22].get 1 := by
          change Value.get 1 _ = Value.get 1 ((argsOf (Machine.ThreadContext.capture x.machine))[22])
          rw [yv 22 (by decide) (by decide), xv 22 (by decide) (by decide), args.df]
        have reY := freadReentry agY runY (ripOfPc agY runY pcY)
        have bankPush : BytesKept mid y.machine.external (frameKeep s₀) := by
          rw [stored']; exact frameKeepPushed slot frameMid.heap.window
        have frame80 : TokFrame l entry H₀ (ds ++ p) J y.machine 80 :=
          (frameMid.push (s' := y.machine) stored' rfl rspY rbpY fsY dfY reY initJ bankPush slot.top).travel
            (outsideGap outside)
        have closedStart := phase.frame.outside cut.closed
        have gap0 := OrdinaryTravel.noReturn outside.noEntry closedStart.noCrossing
        have heapY : HeapAt l (ds ++ p) J :=
          heapOnMain phase.heap gap0 (by rw [stateY]; exact frame80.heap.inv)
        -- `PhysicalFacts` at `y.machine` across both stores
        have filesMid : Files k mid := Files.store ⟨physG.apart, rfl, fun _ _ _ _ => rfl⟩ wrCellK
        have wrPushMid : Writable code mid (S - 80) 8 := by
          rw [show S - 80 = root - BitVec.ofNat 64 1056 by dsimp [root, base]; bv_omega]
          exact frameMid.heap.window.writeAt (k := 1056) (n := 8) (by decide) (by decide)
        have filesY : Files k y.machine.external :=
          stored' ▸ Files.store filesMid wrPushMid
        obtain ⟨_, eqFrBoth⟩ := frBoth.eq
        have physY : AllocatorReplies.PhysicalFacts l y.machine :=
          physG.backing (by rw [eqFrBoth]) ⟨filesY.2.1, filesY.2.2⟩
            ⟨fun q hq => frBoth.nextPage ▸ physG.space.allocated.files q (filesY.2.1 ▸ hq),
             fun a q off found => frBoth.nextPage ▸ physG.space.allocated.mapped a q off (frBoth.space ▸ found)⟩
            filesY.1
        -- `FileStateAt` at `y.machine` via `fileStateAt_of_kept`
        have fileK : FileStateAt l J {x.machine with external := k} fp (Build.filePos i + 8) :=
          phase.file.timers times
        obtain ⟨_, ownFp, _, _⟩ := fileK.stdio.heapFiles ⟨fp, .tokenizer⟩ List.mem_cons_self
        have vocNeFp := allocNeOfSizeNe invK ownVoc ownFp (by decide) (by decide) (by decide)
        have bothAllocBytes {q : Ptr} {m : Nat} (ownQ : (q, m) ∈ J.allocs) (neVocQ : q ≠ tables.vocab) :
            BytesKept k y.machine.external [(q, m)] := by
          intro r hr idx hidx
          obtain rfl := List.mem_singleton.mp hr
          have rdQ := (FileHeap.allocationAccess invK ownQ).1
          have posB := toNat_add_ofNat rdQ.1 hidx
          have subB : Within (q + BitVec.ofNat 64 idx, 1) (q, m) := by unfold Within; dsimp only at posB ⊢; rw [posB]; omega
          have h1 : memByte mid (q + BitVec.ofNat 64 idx) = memByte k (q + BitVec.ofNat 64 idx) :=
            fr1.bytes _ (by rw [posB]; have := rdQ.1; omega) (fun w' hw' => List.mem_singleton.mp hw' ▸
              injK.apart (by rw [posB]; have := rdQ.1; omega) (Nat.le_trans subCell.2 rdVocK.1)
                (NumDisjoint.within subB subCell (FileHeap.allocationApart invK ownQ ownVoc neVocQ)))
          have h2 : memByte y.machine.external (q + BitVec.ofNat 64 idx) = memByte mid (q + BitVec.ofNat 64 idx) :=
            pushAllocBytes frameMid stored' ownQ (q, m) List.mem_cons_self idx hidx
          exact h2.trans h1
        have bothDataLoad {q : Ptr} {bits : Nat} (lo : 0x416fa0 ≤ q.toNat) (hi : q.toNat + bits / 8 ≤ 0x4181c0) :
            memLoad y.machine.external q bits = memLoad k q bits :=
          (pushStaticLoad frameMid stored' (Nat.le_trans hi (by decide))).trans (midDataLoad lo hi)
        have fileY : FileStateAt l J y.machine fp (Build.filePos i + 8) :=
          fileStateAt_of_kept invK frBoth bothDataLoad (bothAllocBytes ownFp vocNeFp.symm) physY.pipe fileK
        have retWordY : memLoad y.machine.external (S - 80) 64 = Build.Field.piece.pc := by
          rw [stored']; exact memLoad_memStore_kernel Img.code mid (S - 80) (by decide) (by decide) _ wrPushMid
        -- Split `piecePtr = 0` (`nullRead`) vs `piecePtr ≠ 0` (`regularRead`)
        rcases phase.outcome with ptrZero | ⟨ptrNz, ownPiece, pieceNotEntry, pieceNeFp, pieceNeVoc,
            pieceNeSco, pieceFresh0, pieceSep0, accNext, amortNext⟩
        · have dstZero : Build.Field.piece.dst v k = 0 := ptrZero
          have zeroY : (Memory.space y.machine.external).mappingAt? 0 = none := by
            rw [frBoth.space, timersSpaceEq times]; exact phase.zero
          exact indexedToCutWeaken
            (seam.nullRead (.inr rfl) (by rw [sizeVal]; exact (Build.recordBytes phase.inside).1)
              (by rw [sizeVal]; exact (Build.recordBytes phase.inside).2.1)
              dstZero zeroY phase.regs.file slotEq v5 phase.regs.fs phase.regs.df retWordY
              frame80 heapY physY fileY args stored outside.exhausted stateY agY runY onlyY')
            (by dsimp only [B]; omega)
        · have amortY : AmortizedReceipts l (ds ++ p) (i + 1) := amortNext.travel gap0
          have withinPiece : Within (Build.Field.piece.dst v k, (Build.Field.piece.size v).toNat)
              (Llama2c.word v 0, Build.bytesAt i + 1) := by
            change (Llama2c.word v 0).toNat ≤ (Llama2c.word v 0).toNat ∧
              (Llama2c.word v 0).toNat + (Build.Field.piece.size v).toNat ≤ (Llama2c.word v 0).toNat + (Build.bytesAt i + 1)
            rw [sizeVal]; omega
          have valid := Calls.Tokenizer.Frozen.entries.atCursor phase.inside
          have fits : Build.filePos i + 8 + (Build.Field.piece.size v).toNat ≤ Spec.Llama2c.tokLen := by
            rw [sizeVal]
            have bound : Build.filePos i + 8 + Build.bytesAt i ≤ Spec.Llama2c.tokBytes.size := valid.fits
            have hsz : Spec.Llama2c.tokBytes.size = Spec.Llama2c.tokLen := by decide +kernel
            omega
          have callRes := seam.regularRead (.inr (.inr rfl))
            (by rw [sizeVal]; exact (Build.recordBytes phase.inside).1)
            (by rw [sizeVal]; exact (Build.recordBytes phase.inside).2.1) fits
            (.inl ⟨Llama2c.word v 0, Build.bytesAt i + 1, ownPiece, pieceNeFp, withinPiece⟩)
            phase.regs.file slotEq phase.regs.fs phase.regs.df retWordY
            frame80 heapY physY fileY args stored outside.exhausted stateY agY runY onlyY'
            (b := b + (shortReadBudget + armedCount l.initial.external) + (2 + armedCount l.initial.external))
            (fun {ds1 y1 out} post =>
              afterRegularRead (.inr (.inr rfl)) cut initJ phase.regs v39 frame80 heapY fileY
                (.inl ⟨Llama2c.word v 0, Build.bytesAt i + 1, ownPiece, withinPiece⟩) amortY args post
                (fun {dsZ z w2} ok => by
                  have dstApart : (∃ a n, (a, n) ∈ J.allocs ∧ Within (Build.Field.piece.dst v k, (Build.Field.piece.size v).toNat) (a, n)) ∨
                      (Build.Field.piece.dst v k = S - 60 ∧ (Build.Field.piece.size v).toNat = 4) :=
                    .inl ⟨Llama2c.word v 0, Build.bytesAt i + 1, ownPiece, withinPiece⟩
                  have invY := frame80.heap.inv
                  have injY := frame80.heap.window.injective
                  have rdPieceY := (FileHeap.allocationAccess invY ownPiece).1
                  have allocApartPiece {q : Ptr} {m : Nat} (ownQ : (q, m) ∈ J.allocs) (neP : q ≠ Llama2c.word v 0)
                      (idx' : Nat) (hidx' : idx' < m) :
                      Apart y.machine.external (q + BitVec.ofNat 64 idx') 1
                        (Build.Field.piece.dst v k) (Build.Field.piece.size v).toNat := by
                    have rdQ := (FileHeap.allocationAccess invY ownQ).1
                    have posB := toNat_add_ofNat rdQ.1 hidx'
                    have subB : Within (q + BitVec.ofNat 64 idx', 1) (q, m) := by unfold Within; dsimp only at posB ⊢; rw [posB]; omega
                    exact injY.apart (by rw [posB]; have := rdQ.1; omega) (Nat.le_trans withinPiece.2 rdPieceY.1)
                      (NumDisjoint.within subB withinPiece (FileHeap.allocationApart invY ownQ ownPiece neP))
                  -- `tables.ptr y i = Llama2c.word v 0`, preserved to `z`!
                  have ptrIY : tables.ptr y.machine.external i = Llama2c.word v 0 := by
                    unfold Llama2c.BuildTokenizer.Tables.ptr
                    have hMid : memLoad mid (tables.cell i) 64 = Llama2c.word v 0 :=
                      memLoad_memStore_kernel Img.code k (tables.cell i) (by decide) (by decide) (Llama2c.word v 0) wrCellK
                    have hPush : memLoad y.machine.external (tables.cell i) 64 = memLoad mid (tables.cell i) 64 :=
                      FileHeap.fieldKept (pushAllocBytes frameMid stored' ownVoc) List.mem_cons_self
                        (by have := phase.inside; omega)
                    exact hPush.trans hMid
                  have vocKeptYZ := allocBytesAfterRead ok frame80 ownFp ownVoc vocNeFp (allocApartPiece ownVoc pieceNeVoc.symm)
                  have ptrIZ : tables.ptr z.machine.external i = Llama2c.word v 0 := by
                    have h1 : tables.ptr z.machine.external i = tables.ptr y.machine.external i := by
                      unfold Llama2c.BuildTokenizer.Tables.ptr Llama2c.BuildTokenizer.Tables.cell
                      exact FileHeap.fieldKept vocKeptYZ List.mem_cons_self (by have := phase.inside; omega)
                    exact h1.trans ptrIY
                  -- Prior `tables.ptr z k' = tables.ptr x k'` for `k' < i`
                  have ptrPriorZ (k' : Nat) (hk' : k' < i) :
                      tables.ptr z.machine.external k' = tables.ptr x.machine.external k' := by
                    unfold Llama2c.BuildTokenizer.Tables.ptr Llama2c.BuildTokenizer.Tables.cell
                    have h1 : memLoad z.machine.external (tables.vocab + BitVec.ofNat 64 (8 * k')) 64 =
                        memLoad y.machine.external (tables.vocab + BitVec.ofNat 64 (8 * k')) 64 :=
                      FileHeap.fieldKept vocKeptYZ List.mem_cons_self (by omega)
                    have h2 : memLoad y.machine.external (tables.vocab + BitVec.ofNat 64 (8 * k')) 64 =
                        memLoad mid (tables.vocab + BitVec.ofNat 64 (8 * k')) 64 :=
                      FileHeap.fieldKept (pushAllocBytes frameMid stored' ownVoc) List.mem_cons_self (by omega)
                    have h3 : memLoad mid (tables.vocab + BitVec.ofNat 64 (8 * k')) 64 =
                        memLoad k (tables.vocab + BitVec.ofNat 64 (8 * k')) 64 := by
                      have posK' := toNat_add_ofNat rdVocK.1 (i := 8 * k') (by omega)
                      apply fr1.load (by rw [posK']; have := rdVocK.1; omega)
                      intro w' hw'; obtain rfl := List.mem_singleton.mp hw'
                      exact injK.apart (by rw [posK']; have := rdVocK.1; omega)
                        (by rw [cellPosK]; have := rdVocK.1; omega) (.inl (by dsimp only; rw [posK', cellPosK]; omega))
                    exact h1.trans (h2.trans (h3.trans (timersMemLoadEq times _ _)))
                  -- `Object`, `StdioImageFacts`, `gs` at `y` and `z`
                  have objY : Build.Object y.machine.external (base + 368) tables := by
                    have objK : Build.Object k (base + 368) tables :=
                      ⟨readableTimers phase.objectWords.read times, (timersMemLoadEq times _ _).trans phase.objectWords.vocab,
                        (timersMemLoadEq times _ _).trans phase.objectWords.scores, (timersMemLoadEq times _ _).trans phase.objectWords.sorted,
                        (timersMemLoadEq times _ _).trans phase.objectWords.count, (timersMemLoadEq times _ _).trans phase.objectWords.maximum,
                        fun c => ⟨(timersMemLoadEq times _ _).trans (phase.objectWords.byte c).1,
                          (timersMemLoadEq times _ _).trans (phase.objectWords.byte c).2⟩⟩
                    have objLd {off bits : Nat} (fit : off + bits / 8 ≤ 544) :
                        memLoad y.machine.external (base + 368 + BitVec.ofNat 64 off) bits =
                          memLoad k (base + 368 + BitVec.ofNat 64 off) bits := by
                      have eqA : base + 368 + BitVec.ofNat 64 off = root - BitVec.ofNat 64 (600 - off) := by
                        dsimp [root, base]
                        have h600 : (600 : Nat) = off + (600 - off) := by omega
                        have hbv : (BitVec.ofNat 64 600 : BitVec 64) = BitVec.ofNat 64 off + BitVec.ofNat 64 (600 - off) := by
                          rw [← BitVec.ofNat_add, ← h600]
                        bv_omega
                      rw [eqA]
                      exact (pushStackLoad frameMid stored' (by omega) (by omega)).trans
                        (midWinLoad (by omega) (by omega))
                    refine ⟨frBoth.readable objK.read,
                      by simpa using (objLd (off := 0) (bits := 64) (by decide)).trans (by simpa using objK.vocab),
                      (objLd (off := 8) (bits := 64) (by decide)).trans objK.scores,
                      (objLd (off := 16) (bits := 64) (by decide)).trans objK.sorted,
                      (objLd (off := 24) (bits := 32) (by decide)).trans objK.count,
                      (objLd (off := 28) (bits := 32) (by decide)).trans objK.maximum,
                      fun c => ?_⟩
                    have hc : 2 * c.toNat + 32 + 1 < 544 := by have := c.toNat_lt; omega
                    have e1 : base + 368 + BitVec.ofNat 64 (2 * c.toNat) + 32 =
                        base + 368 + BitVec.ofNat 64 (2 * c.toNat + 32) := by rw [BitVec.ofNat_add]; bv_omega
                    have e2 : base + 368 + BitVec.ofNat 64 (2 * c.toNat) + 32 + 1 =
                        base + 368 + BitVec.ofNat 64 (2 * c.toNat + 33) := by rw [BitVec.ofNat_add]; bv_omega
                    exact ⟨by rw [e1]; exact (objLd (off := 2 * c.toNat + 32) (bits := 8) (by omega)).trans (by rw [← e1]; exact (objK.byte c).1),
                      by rw [e2]; exact (objLd (off := 2 * c.toNat + 33) (bits := 8) (by omega)).trans (by rw [← e2]; exact (objK.byte c).2)⟩
                  have objZ := objectAfterRead ok frame80 ownFp dstApart objY
                  have imgK := phase.stdioImage.timers times
                  have imgY : StdioImageFacts l y.machine := by
                    refine ⟨⟨fun q n lo hi => frBoth.readable (imgK.1.access q n lo hi),
                        fun q lo hi => by
                          have h8 : memLoad y.machine.external q 8 = memLoad k q 8 :=
                            (pushStaticLoad frameMid stored' (p := q) (bits := 8) (Nat.le_trans hi (by decide))).trans
                              (loadMidForeign (rodataForeign lo hi) (Nat.le_trans hi (by decide)))
                          have hb : memByte y.machine.external q = memByte k q := by
                            have := congrArg BitVec.toNat h8; simp [memLoad] at this; exact UInt8.toNat_inj.mp this
                          exact hb.trans (imgK.1.byte q lo hi),
                        frame80.heap.window.injective⟩,
                      (bothDataLoad (by decide) (by decide)).trans imgK.2.1,
                      fun eof => by
                        have eofK : (Musl.Stdio.field k Musl.Stdio.stdin 0 32 &&& 16) ≠ 0 := by
                          unfold Musl.Stdio.field at eof ⊢; rwa [bothDataLoad (by decide) (by decide)] at eof
                        have pEq : y.machine.external.pipes = k.pipes := by rw [eqFrBoth]
                        have pbEq : Llama2c.pipeBytes y.machine l.ports.source =
                            Llama2c.pipeBytes {x.machine with external := k} l.ports.source := by
                          simp only [Llama2c.pipeBytes, KernelData.pipe?, pEq]
                        rw [pbEq]; exact imgK.2.2 eofK⟩
                  have gsY : Readable y.machine.external 0x417324 4 ∧ memLoad y.machine.external 0x417324 32 = 64 :=
                    ⟨frBoth.readable (readableTimers phase.gs.1 times),
                      (bothDataLoad (by decide) (by decide)).trans ((timersMemLoadEq times _ _).trans phase.gs.2)⟩
                  obtain ⟨imgZ, gsZ⟩ := imageGsAfterRead ok frame80 ownFp dstApart imgY gsY
                  -- `entryBytes` at `z`
                  have entryBytesZ : BytesKept s₀.external z.machine.external H₀.allocs := by
                    intro r hr idx hidx
                    have ownR := phase.entryAllocs r hr
                    have neFpR : r.1 ≠ fp := fun eq => phase.fpNotEntry r.2 (eq ▸ hr)
                    have vocNotEntry : ∀ n, (tables.vocab, n) ∉ H₀.allocs := by
                      have h := phase.vocabNotEntry
                      rw [show reg s₀ .rsp + 8 + 368 = base + 368 from rfl, phase.objectWords.vocab] at h
                      exact h hVoc
                    have neVocR : r.1 ≠ tables.vocab := fun eq => vocNotEntry r.2 (eq ▸ hr)
                    have nePieceR : r.1 ≠ Llama2c.word v 0 := fun eq => pieceNotEntry r.2 (eq ▸ hr)
                    have keptYZ := allocBytesAfterRead ok frame80 ownFp ownR neFpR (allocApartPiece ownR nePieceR)
                    exact (keptYZ r List.mem_cons_self idx hidx).trans
                      ((bothAllocBytes ownR neVocR r List.mem_cons_self idx hidx).trans
                        ((timersMemByteEq times _).trans (phase.entryBytes r hr idx hidx)))
                  have extraZ : LoopExtra l entry H₀ dsZ J z.machine fp (i + 1) :=
                    ⟨ok.physical, ok.amortized, by rw [ok.space, frBoth.space, timersSpaceEq times]; exact phase.zero,
                     phase.fpNotEntry,
                     by simpa only [base, S, s₀, objZ.vocab] using (by
                        have h := phase.vocabNotEntry; simpa only [base, S, s₀, phase.objectWords.vocab] using h),
                     by simpa only [base, S, s₀, objZ.scores] using (by
                        have h := phase.scoresNotEntry; simpa only [base, S, s₀, phase.objectWords.scores] using h),
                     imgZ, ok.mxcsr, phase.entryAllocs, entryBytesZ, gsZ⟩
                  -- `Records tables J z.machine.external i` + `Build.PieceRead`
                  have ownSco := phase.tableAlloc.2
                  have scoNeFp := allocNeOfSizeNe invY ownSco ownFp (by decide) (by decide) (by decide)
                  have scoNeVoc := allocNeOfSizeNe invK ownSco ownVoc (by decide) (by decide) (by decide)
                  have scoKeptYZ := allocBytesAfterRead ok frame80 ownFp ownSco scoNeFp (allocApartPiece ownSco pieceNeSco.symm)
                  have recsZ : Llama2c.BuildTokenizer.Records tables J z.machine.external i := by
                    refine ⟨recs0.bound, ownVoc, ownSco, fun m' hm' => ?_, fun a ha b' hb' ne => by
                      rw [ptrPriorZ a ha, ptrPriorZ b' hb']; exact recs0.distinct a ha b' hb' ne⟩
                    have e0 := recs0.entries m' hm'
                    have ownM := e0.owned
                    have lenM : (Calls.Tokenizer.piece m').length ≤ 27 := (Calls.Tokenizer.pieceSize m' (by omega)).2.1
                    have mNeFp := allocNeOfSizeNe invY ownM ownFp (by omega) (by decide) (by omega)
                    have mNeVoc := allocNeOfSizeNe invK ownM ownVoc (by omega) (by decide) (by omega)
                    have mNePiece : tables.ptr x.machine.external m' ≠ Llama2c.word v 0 := (pieceFresh0 m' hm').symm
                    have mKeptYZ := allocBytesAfterRead ok frame80 ownFp ownM mNeFp (allocApartPiece ownM mNePiece)
                    have strZ : ProvableZdr.Llama2c.CString z.machine.external (tables.ptr x.machine.external m')
                        (Calls.Tokenizer.piece m') := by
                      refine ⟨e0.string.1, (FileHeap.allocationAccess ok.frame.heap.inv ownM).1, fun j' hj' => ?_⟩
                      have hjLt : j' < (Calls.Tokenizer.piece m').length + 1 := by simpa using hj'
                      exact (FileHeap.fieldKept mKeptYZ List.mem_cons_self (by omega)).trans
                        ((FileHeap.fieldKept (bothAllocBytes ownM mNeVoc) List.mem_cons_self (by omega)).trans
                          ((timersMemLoadEq times _ _).trans (e0.string.2.2 j' hj')))
                    have scoM : memLoad z.machine.external (tables.score m') 32 = Build.scoreAt m' :=
                      (FileHeap.fieldKept scoKeptYZ List.mem_cons_self (by omega)).trans
                        ((FileHeap.fieldKept (bothAllocBytes ownSco scoNeVoc) List.mem_cons_self (by omega)).trans
                          ((timersMemLoadEq times _ _).trans e0.score))
                    exact ⟨ptrPriorZ m' hm' ▸ ownM, ptrPriorZ m' hm' ▸ strZ, scoM⟩
                  have scoreIZ : memLoad z.machine.external (tables.score i) 32 = Build.scoreAt i :=
                    (FileHeap.fieldKept scoKeptYZ List.mem_cons_self (by have := phase.inside; omega)).trans
                      ((FileHeap.fieldKept (bothAllocBytes ownSco scoNeVoc) List.mem_cons_self (by have := phase.inside; omega)).trans
                        ((timersMemLoadEq times _ _).trans phase.score))
                  -- `Build.recordLen w2 z.machine.external = BitVec.ofNat 32 (Build.bytesAt i)` (stack `S - 60`)
                  have lengthZ : Build.recordLen w2 z.machine.external = BitVec.ofNat 32 (Build.bytesAt i) := by
                    have eq60 : Llama2c.word w2 4 + 12 = S - 60 := by
                      have := ok.regs.stack; rw [mainCaller_rsp] at this; dsimp only [S, s₀]; bv_omega
                    have eq60Old : Llama2c.word v 4 + 12 = S - 60 := by rw [v4]; bv_omega
                    have eq60Root : S - 60 = root - BitVec.ofNat 64 1036 := by dsimp [root, base]; bv_omega
                    unfold Build.recordLen; rw [eq60]
                    have hYZ : memLoad z.machine.external (S - 60) 32 = memLoad y.machine.external (S - 60) 32 := by
                      apply memLoad_congr; intro idx' hidx'
                      have rd60 := frame80.heap.window.readAt (k := 1036) (n := 4) (by decide) (by decide)
                      have pos60 : (root - BitVec.ofNat 64 1036).toNat = root.toNat - 1036 := frame80.heap.window.at_ (k := 1036) (by decide)
                      have pos80 : (root - BitVec.ofNat 64 1056).toNat = root.toNat - 1056 := frame80.heap.window.at_ (k := 1056) (by decide)
                      have eq80 : S - 80 = root - BitVec.ofNat 64 1056 := by dsimp [root, base]; bv_omega
                      have posB := toNat_add_ofNat (eq60Root ▸ rd60.1) hidx'
                      have inW : InWindow root 32712 56 (S - 60 + BitVec.ofNat 64 idx', 1) := by
                        refine ⟨1036 - idx', by omega, by omega, ?_⟩
                        dsimp [root, base]
                        have h1036 : (1036 : Nat) = idx' + (1036 - idx') := by omega
                        have hbv : (BitVec.ofNat 64 1036 : BitVec 64) = BitVec.ofNat 64 idx' + BitVec.ofNat 64 (1036 - idx') := by
                          rw [← BitVec.ofNat_add, ← h1036]
                        bv_omega
                      obtain ⟨area, harea, loA, hiA⟩ := frame80.layout.stackForeign
                      have subW := Llama2c.Calls.HeapHere.within frame80.heap.window inW
                      have fB : FileHeap.Foreign (heapEnv l) (S - 60 + BitVec.ofNat 64 idx') 1 :=
                        ⟨area, harea, Nat.le_trans loA subW.1, Nat.le_trans subW.2 hiA⟩
                      have limB : (S - 60 + BitVec.ofNat 64 idx').toNat + 1 ≤ Memory.userLimit := by
                        rw [posB]; have := eq60Root ▸ rd60.1; omega
                      have apD : Apart y.machine.external _ 1 (Build.Field.piece.dst v k) (Build.Field.piece.size v).toNat :=
                        injY.apart limB (Nat.le_trans withinPiece.2 rdPieceY.1)
                          (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ withinPiece (alloc_foreign invY ownPiece fB).symm)
                      have apFp : Apart y.machine.external _ 1 fp allocationBytes :=
                        injY.apart limB (FileHeap.allocationAccess invY ownFp).1.1 (alloc_foreign invY ownFp fB).symm
                      have floorW : 0x419000 ≤ root.toNat - 32712 := frame80.layout.stackBase
                      have apErrno : Apart y.machine.external _ 1 0x4180ac 4 :=
                        injY.apart limB (by decide) (.inr (by change 0x4180ac + 4 ≤ _; rw [posB, eq60Root, pos60]; omega))
                      exact ok.keptByte _ (by omega) apD apFp apErrno
                        (.inl (by rw [eq80, pos80, posB, eq60Root, pos60]; have := frame80.heap.window.low; omega))
                    have hYK : memLoad y.machine.external (S - 60) 32 = memLoad k (S - 60) 32 := by
                      rw [eq60Root]
                      exact (pushStackLoad frameMid stored' (by decide) (by decide)).trans
                        (midWinLoad (by decide) (by decide))
                    exact hYZ.trans (hYK.trans ((timersMemLoadEq times _ _).trans (eq60Old ▸ phase.length)))
                  have w2_4 : Llama2c.word w2 4 + 12 = root - BitVec.ofNat 64 1036 := by
                    have := ok.regs.stack; rw [mainCaller_rsp] at this; dsimp only [root, base, S, s₀]; bv_omega
                  have w2_5 : Llama2c.word w2 5 = base + 368 := by
                    have := ok.regs.object; rw [mainCaller_rsp] at this; dsimp only [base, S, s₀]; bv_omega
                  have pieceReadZ : Build.PieceRead tables J w2 z.machine.external i := {
                    inside := phase.inside
                    prior := recsZ
                    index := ok.regs.offset
                    limit := ok.regs.limit
                    readLength := w2_4 ▸ ok.frame.heap.window.readAt (k := 1036) (n := 4) (by decide) (by decide)
                    length := lengthZ
                    readTable := by
                      rw [w2_5, show base + 368 = root - BitVec.ofNat 64 600 by dsimp [root, base]; bv_omega]
                      exact ok.frame.heap.window.readAt (k := 600) (n := 8) (by decide) (by decide)
                    table := w2_5 ▸ objZ.vocab
                    owned := by rw [ptrIZ, (Build.recordBytes phase.inside).2.2.1]; exact ownPiece
                    fresh := fun j hj => by rw [ptrPriorZ j hj, ptrIZ]; exact (pieceFresh0 j hj).symm
                    score := scoreIZ
                    bytes := fun j hj => by
                      have hjB : j < Build.bytesAt i := by rw [← (Build.recordBytes phase.inside).2.2.1]; exact hj
                      have hByte := ok.fullBytes j (by rw [sizeVal]; exact hjB)
                      rw [ptrIZ]
                      exact hByte.trans (congrArg UInt8.toBitVec (pieceByteOfTok phase.inside hjB)) }
                  have tfEq (j : Nat) (hj : j < 26) :
                      transformerField z.machine.external (S + 8 + 80) j =
                        transformerField x.machine.external (S + 8 + 80) j :=
                    (transformerFieldKept ok.frame.kept hj).trans (transformerFieldKept phase.frame.kept hj).symm
                  have sepZ : ∀ j < 26,
                      let q := transformerField z.machine.external (S + 8 + 80) j
                      q ≠ 0 → q ≠ tables.vocab ∧ q ≠ tables.scores ∧
                        ∀ k' < i, q ≠ tables.ptr z.machine.external k' := by
                    intro j hj
                    simp only [tfEq j hj]
                    intro nz
                    obtain ⟨nv, ns, prev⟩ := phase.separate j hj nz
                    exact ⟨nv, ns, fun k' hk' => by rw [ptrPriorZ k' hk']; exact prev k' hk'⟩
                  have fileNextZ : FileStateAt l J z.machine fp (Build.filePos (i + 1)) := by
                    have eqPos : Build.filePos i + 8 + (Build.Field.piece.size v).toNat = Build.filePos (i + 1) := by
                      rw [sizeVal, Build.fileNext]
                    exact eqPos ▸ ok.file
                  exact next ⟨phase.inside, ok.exhausted, ok.state, ok.agrees, ok.running, ok.only, ok.regs,
                    ok.frame, ok.heap, accNext, fileNextZ, extraZ, pieceReadZ,
                    ptrIZ ▸ pieceNotEntry, ptrIZ ▸ pieceNeFp, ptrIZ ▸ pieceNeVoc, ptrIZ ▸ pieceNeSco,
                    fun j hj => by rw [tfEq j hj, ptrIZ]; exact pieceSep0 j hj,
                    sepZ, objZ, phase.pipe⟩))
          exact indexedToCutWeaken callRes (by dsimp only [B]; omega))
    exact indexedToCutWeaken walked (by
      have := phase.frame.kernel.armedBound; unfold pieceReadCost; dsimp only [B]; omega)

end ProvableZdr.Llama2c.BuildTokenizer.Machine
