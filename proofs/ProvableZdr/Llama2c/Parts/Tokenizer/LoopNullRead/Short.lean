import ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead.Post
import ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead.RetPhase
import ProvableZdr.Llama2c.BuildTokenizer.Machine.ShortReadExit
import ProvableZdr.Llama2c.BuildTokenizer.Machine.LoopExtra
import ProvableZdr.Llama2c.BuildTokenizer.Machine.RecordReadStages
import ProvableZdr.Llama2c.BuildTokenizer.Machine.GuardSpan

/-! After the null read's RET: the guard block sees zero items and takes the
    short-read exit at block 22 (`ShortReadExit`). -/

namespace ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Main.BuildTokenizerSampler ProvableZdr.Llama2c.Main.Cleanup ProvableZdr.Mallocng ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c.Calls ProvableZdr.Llama2c.BuildTokenizer ProvableZdr.Llama2c.BuildTokenizer.Machine
open ProvableZdr.Mallocng.ScratchDepth.Interior ProvableZdr.Llama2c.MapWeights ProvableZdr.Llama2c.Composition.CallLegs.LocalExpiry

set_option maxRecDepth 16000

private theorem liveGuard (f : Build.Field) (hf : f = .score ∨ f = .piece) :
    ∀ j ∈ ([4, 5, 22, 53] : List Nat),
      (j, j) ∈ entryMap (Fn.build_tokenizer.live (f.label + 1)) := by
  rcases hf with rfl | rfl <;> decide +kernel

private theorem liveShort : ∀ j ∈ ([4, 5, 22, 53] : List Nat),
    (j, j) ∈ entryMap (Fn.build_tokenizer.live 22) := by decide +kernel

private theorem blockVal {label : Nat} {body} {y : State image} {tid v m}
    (active : AtThread tid y (Build.block label body v m entryStack)) (i : Nat) (hi : i < Reg.count)
    (live : (i, i) ∈ instrs.knows (Build.block label body v m entryStack)) :
    (argsOf (Machine.ThreadContext.capture y.machine))[i] = v[i] := by
  rw [argsOf_get, Reg.ofContext_capture]
  exact (active.relation.boundary.at_knows i i live).2.symm

private theorem guardReentry {l : Launch} (f : Build.Field) (hf : f = .score ∨ f = .piece)
    {y : State image} {v m} (ag : Agrees instrs.lifting y)
    (run : Running y l.tid (guardThread f v m)) : Reentry y.machine := by
  rcases hf with rfl | rfl
  · have pc : Thread.pc image (guardThread .score v m) = some 0x404459 := by
      rw [builderPc rfl]; change some (place_build_tokenizer.pc _ (Fn.build_tokenizer.fn.code.firsts.get 13 + 0)) = _; decide +kernel
    exact LoopPC.b13.reentry ag run (ripOfPc ag run pc)
  · have pc : Thread.pc image (guardThread .piece v m) = some 0x4044af := by
      rw [builderPc rfl]; change some (place_build_tokenizer.pc _ (Fn.build_tokenizer.fn.code.firsts.get 18 + 0)) = _; decide +kernel
    exact LoopPC.b18.reentry ag run (ripOfPc ag run pc)

/-- The memory facts the short exit needs at a store after the RET. -/
structure ShortMem (l : Launch) (entry : List Decision) (J : HeapState) (y : State image) (fp : Ptr)
    (k : KernelData) : Prop where
  mem : TokMem l entry J k
  stdio : PipeStdioInv l (FileHeap.owns J) [⟨fp, .tokenizer⟩] { y.machine with external := k }
  consumed : ExitFile.consumed k fp
  pristine : Llama2c.Main.BuildTokenizerSampler.Pristine l { y.machine with external := k }

/-- **The null read's continuation after its RET**: guard block, then block 22. -/
theorem nullRetCont {l entry H₀} {f : Build.Field} {dsY J y fp pos R} {vals : Regs} {store : KernelData}
    (hf : f = .score ∨ f = .piece)
    (cut : CutState l .tokenizer entry H₀)
    (init : J.ctx.initDone ≠ 0)
    (frame80 : TokFrame l entry H₀ dsY J y.machine 80) (heapY : HeapAt l dsY J)
    (fileY : FileStateAt l J y.machine fp pos)
    (rspV : Llama2c.word vals 4 = reg (atPrefix l entry) .rsp - 72)
    (rbpV : Llama2c.word vals 5 = reg (atPrefix l entry) .rsp + 8 + 368)
    (fsV : Llama2c.word vals 53 = 0x418078)
    (dfV : vals[22].get 1 = 0)
    (zero : Llama2c.word vals 0 = 0)
    (facts : ∀ k, TimersExpired store k → ShortMem l entry J y fp k) :
    RetCont l .tokenizerBack (TokStop l entry)
      ((shortReadBudget + armedCount l.initial.external) + (2 + armedCount l.initial.external)) dsY R
      (Build.block (f.label + 1) f.afterBody vals store entryStack) := by
  intro q x z u v i _ _ shiftW _ ag1 run1' only1 phys1 kern1 ex1 at1 pre1 noE1
  obtain ⟨k1, times1, rfl⟩ := shiftW
  have run1 : Running z l.tid (guardThread f vals k1) := run1'
  have store1 : k1 = z.machine.external := (running_relation ag1 run1).store
  subst store1
  have sm := facts _ times1
  let s₀ := atPrefix l entry
  let S := reg s₀ .rsp
  obtain ⟨suffix, hsuffix⟩ := pre1
  have noE1' : OrdinaryTravel.NoEntry l dsY (dsY ++ suffix) := by rw [hsuffix]; exact noE1
  have walk1 : CallLegs.WalkReceipts l (dsY ++ suffix) dsY (dsY ++ suffix) :=
    .gap (List.prefix_append dsY suffix) (fun e a b c pub => noE1' e a b c pub)
  rw [← hsuffix] at ex1 at1 ⊢
  let ds1 := dsY ++ suffix
  have act1 : AtThread l.tid z (guardThread f vals z.machine.external) := ⟨ag1, run1⟩
  have r1 (j : Nat) (hj : j < Reg.count) (m : j ∈ ([4, 5, 22, 53] : List Nat)) :
      (argsOf (Machine.ThreadContext.capture z.machine))[j] = vals[j] :=
    blockVal act1 j hj (by
      rcases hf with rfl | rfl
      · exact liveGuard .score (.inl rfl) j m
      · exact liveGuard .piece (.inr rfl) j m)
  have rsp1 : reg z.machine .rsp = S - BitVec.ofNat 64 72 := by
    have e := (argsOf_get64 _ 4 (by decide)).symm.trans (congrArg (Value.get 64) (r1 4 (by decide) (by decide)))
    change reg z.machine .rsp = Llama2c.word vals 4 at e
    rw [e, rspV]; rfl
  have rbp1 : reg z.machine .rbp = S + 8 + 368 := by
    have e := (argsOf_get64 _ 5 (by decide)).symm.trans (congrArg (Value.get 64) (r1 5 (by decide) (by decide)))
    change reg z.machine .rbp = Llama2c.word vals 5 at e
    rw [e, rbpV]
  have fs1 : Llama2c.word (argsOf (Machine.ThreadContext.capture z.machine)) 53 = 0x418078 := by
    change Value.get 64 _ = _
    rw [r1 53 (by decide) (by decide)]; exact fsV
  have df1 : (argsOf (Machine.ThreadContext.capture z.machine))[22].get 1 = 0 := by
    rw [r1 22 (by decide) (by decide)]; exact dfV
  have re1 : Reentry z.machine := guardReentry f hf ag1 run1
  have frame1 : TokFrame l entry H₀ ds1 J z.machine 72 :=
    (TokFrame.ofMem frame80 sm.mem rsp1 rbp1 fs1 df1 kern1 re1 init).travel walk1
  have closedC := frame80.outside cut.closed
  have gap1 := OrdinaryTravel.noReturn noE1' closedC.noCrossing
  have heap1 : HeapAt l ds1 J :=
    heapOnMain heapY gap1 (by rw [at1]; exact frame1.heap.inv)
  have src1 : GuardSource l z := ⟨kern1, phys1⟩
  have stdio1 : PipeStdioInv l (FileHeap.owns J) [⟨fp, .tokenizer⟩] z.machine := sm.stdio.sameStore rfl
  have walked := guardWalk (f := f) (entry := entry) src1 ex1 at1 ag1 run1 only1
    (b := shortReadBudget + armedCount l.initial.external)
    (fun {now z2 th} gpos ag2 run2 only2 pc2 => by
      obtain ⟨q2, k2, w2, rfl, outside2, state2, times2, kept2, storeZ, rfl, active2, onlyZ⟩ :=
        gpos.atTarget src1 run2 pc2
      obtain ⟨frameG, _⟩ := frame1.timers phys1.safe times2
      have physZ := physicalSameStore (PhysicalFacts.timers phys1 times2) (s' := z2.machine) storeZ
      have keptR (j : Nat) (hj : j < Reg.count) (m : j ∈ ([4, 5, 22, 53] : List Nat))
          (zv : (argsOf (Machine.ThreadContext.capture z2.machine))[j] = w2[j]) :
          (argsOf (Machine.ThreadContext.capture z2.machine))[j] =
            (argsOf (Machine.ThreadContext.capture z.machine))[j] := by
        rw [zv, kept2.get j hj (by intro h19; simp at m h19; omega), r1 j hj m]
      have closedR := frame1.outside cut.closed
      have gapZ := OrdinaryTravel.noReturn outside2.noEntry closedR.noCrossing
      have zero' : ¬ Llama2c.word vals 0 = 1 := by rw [zero]; decide
      have thread : guardNextThread f vals w2 k2 = Build.block 22 Fn.build_tokenizer.b22 w2 k2 entryStack := by
        unfold guardNextThread; simp only [zero', ↓reduceIte]
      rw [thread] at active2
      have zv (j : Nat) (hj : j < Reg.count) (m : j ∈ ([4, 5, 22, 53] : List Nat)) :=
        blockVal active2 j hj (liveShort j m)
      have pcS : Thread.pc image (Build.block 22 Fn.build_tokenizer.b22 w2 k2 entryStack) = some shortPc := by
        rw [builderPc rfl]
      have reZ := shortReentry ag2 active2.running (ripOfPc ag2 active2.running pcS)
      have k4 := keptR 4 (by decide) (by decide) (zv 4 (by decide) (by decide))
      have k5 := keptR 5 (by decide) (by decide) (zv 5 (by decide) (by decide))
      have k22 := keptR 22 (by decide) (by decide) (zv 22 (by decide) (by decide))
      have k53 := keptR 53 (by decide) (by decide) (zv 53 (by decide) (by decide))
      have frameZ := (frameG.reframe (s' := z2.machine) storeZ
        ((argsOf_get64 _ 4 (by decide)).symm.trans ((congrArg (Value.get 64) k4).trans (argsOf_get64 _ 4 (by decide))))
        ((argsOf_get64 _ 5 (by decide)).symm.trans ((congrArg (Value.get 64) k5).trans (argsOf_get64 _ 5 (by decide))))
        (congrArg (Value.get 64) k53) (congrArg (Value.get 1) k22) reZ).travel (outsideGap outside2)
      have heapZ : HeapAt l (ds1 ++ q2) J := heapOnMain heap1 gapZ (by rw [state2]; exact frameZ.heap.inv)
      have stdioZ := (stdioTimers stdio1 times2).sameStore (s' := z2.machine) storeZ
      have consumedZ : ExitFile.consumed z2.machine.external fp := by
        unfold ExitFile.consumed Musl.Stdio.field
        rw [storeZ, timersMemLoadEq times2, timersMemLoadEq times2]
        exact sm.consumed
      have pristineZ : Pristine l z2.machine := by
        have pipesZ : z2.machine.external.pipes = z.machine.external.pipes := by
          rw [storeZ, timersPipesEq times2]
        have pipeEq (id : PipeId) : Spec.Llama2c.pipeBytes z2.machine id =
            Spec.Llama2c.pipeBytes { y.machine with external := z.machine.external } id := by
          simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipesZ]
        refine sm.pristine.ofFields (pipeEq _) (pipeEq _) frameZ.beforeChat.empty ?_
        intro sf _ off _
        unfold Musl.Stdio.field
        rw [storeZ, timersMemLoadEq times2]
      have run22 : Running z2 l.tid (Build.block 22 Fn.build_tokenizer.b22 w2 z2.machine.external entryStack) := by
        rw [storeZ]; exact active2.running
      have fin := shortReadExitOfCut cut frameZ heapZ physZ stdioZ consumedZ pristineZ
        outside2.exhausted state2 ag2 run22 onlyZ
      exact indexedToCutWeaken fin.1 (by have := frameZ.kernel.armedBound; omega))
  exact indexedToCutWeaken walked (by have := kern1.armedBound; omega)

end ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead
