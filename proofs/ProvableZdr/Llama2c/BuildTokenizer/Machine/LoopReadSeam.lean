import ProvableZdr.Llama2c.BuildTokenizer.Machine.GuardSpan
import ProvableZdr.Llama2c.BuildTokenizer.Machine.ReadPost
import ProvableZdr.Llama2c.BuildTokenizer.Machine.RowCompose

/-! Frozen, spec-independent loop `fread` seam (`LoopRegularPost` and
    `LoopReadSeam`) shared between the tokenizer record loop stages
    (`RecordReadStages.lean`, `RecordLoop.lean`) and the `FreadCurrent` +
    `FreadClosure` + `NullRead` proof of `loopReadSeam`.

    `regularBudget` and `nullBudget` are explicit parameters so the loop's
    total budget (`tokLoopCost l regularBudget nullBudget 32000`) is
    launch-uniform (independent of `entry` and `H₀`). -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Musl.Stdio Img Llama2c.Calls

/-- Postcondition delivered by a regular (`dst ≠ 0`) loop `fread` call upon
    returning to `guardThread f out.values y1.machine.external`. -/
structure LoopRegularPost (l : Launch) (entry : List Decision) (H₀ : HeapState)
    (f : Build.Field) (dsY : List Decision) (J : HeapState)
    (y : State image) (v w : Regs) (k : KernelData) (fp : Ptr) (pos : Nat)
    (ds1 : List Decision) (y1 : State image) (out : Musl.Stdio.Fread.Out) : Prop where
  exhausted : (Ladder.trace P l.initial ds1).ending = .exhausted
  state : atPrefix l ds1 = y1.machine
  agrees : Agrees instrs.lifting y1
  running : Running y1 l.tid (guardThread f out.values y1.machine.external)
  only : OnlyTask y1.machine l.tid
  store : out.store = y1.machine.external
  mem : TokMem l entry J y1.machine.external
  physical : AllocatorReplies.PhysicalFacts l y1.machine
  kernel : KernelFacts l y1.machine
  walk : CallLegs.WalkReceipts l ds1 dsY ds1
  noEntry : OrdinaryTravel.NoEntry l dsY ds1
  stdio : PipeStdioInv l (FileHeap.owns J) [⟨fp, .tokenizer⟩] y1.machine
  rsp : Llama2c.word out.values 4 = Llama2c.word w 4 + 8
  saved : CalleeSavedKept w out.values
  df : out.values[22].get 1 = 0
  outcome : Llama2c.word out.values 0 = 0 ∨ Llama2c.word out.values 0 = 1
  space : Memory.space y1.machine.external = Memory.space y.machine.external
  pipes : y1.machine.external.pipes = y.machine.external.pipes
  /-- Every byte outside the destination `(f.dst v k, (f.size v).toNat)`, the
      tokenizer `FILE` allocation `(fp, allocationBytes)`, `errno` `(0x4180ac, 4)`,
      and `fread`'s callee stack scratch `[(root - 32712), S - 80)` is preserved. -/
  keptByte : ∀ (p : Ptr), p.toNat < Memory.userLimit →
    Apart y.machine.external p 1 (f.dst v k) (f.size v).toNat →
    Apart y.machine.external p 1 fp allocationBytes →
    Apart y.machine.external p 1 0x4180ac 4 →
    ((reg (atPrefix l entry) .rsp - 80).toNat ≤ p.toNat ∨
      p.toNat < (reg (atPrefix l entry) .rsp + 8 + 968).toNat - 32712) →
    memByte y1.machine.external p = memByte y.machine.external p
  short : Llama2c.word out.values 0 = 0 → ExitFile.consumed y1.machine.external fp
  full : Llama2c.word out.values 0 = 1 →
    FileStateAt l J y1.machine fp (pos + (f.size v).toNat) ∧
    ∀ t < (f.size v).toNat,
      memLoad y1.machine.external (f.dst v k + BitVec.ofNat 64 t) 8 =
        (Spec.Llama2c.tokBytes.toList.getD (pos + t) 0).toBitVec

/-- Spec-independent loop `fread` seam at `freadEntry` consumed by Stages 1, 2,
    and 4 (`score`, `length`, `piece`). Discharged on `FreadCurrent.regularReadSpec`
    + `FreadClosure` (`tokFreadToCut`) + `NullRead.spec` + `finishTokStoreIndexed`
    + `ShortReadExit`. -/
structure LoopReadSeam (regularBudget nullBudget : Nat)
    (l : Launch) (entry : List Decision) (H₀ : HeapState) : Prop where
  regularRead :
    ∀ {f : Build.Field} {dsY : List Decision} {J : HeapState} {y : State image}
      {v w : Regs} {k : KernelData} {fp : Ptr} {pos : Nat} {b : Nat},
      (f = .score ∨ f = .length ∨ f = .piece) →
      0 < (f.size v).toNat → (f.size v).toNat ≤ 27 →
      pos + (f.size v).toNat ≤ Spec.Llama2c.tokLen →
      ((∃ allocBase allocLen, (allocBase, allocLen) ∈ J.allocs ∧ allocBase ≠ fp ∧
          Within (f.dst v k, (f.size v).toNat) (allocBase, allocLen)) ∨
       (f = .length ∧ f.dst v k = reg (atPrefix l entry) .rsp - 60 ∧ (f.size v).toNat = 4)) →
      f.file v = fp →
      Build.slot v = reg (atPrefix l entry) .rsp - 80 →
      Llama2c.word v 53 = 0x418078 →
      v[22].get 1 = 0 →
      memLoad y.machine.external (reg (atPrefix l entry) .rsp - 80) 64 = f.pc →
      TokFrame l entry H₀ dsY J y.machine 80 →
      HeapAt l dsY J →
      AllocatorReplies.PhysicalFacts l y.machine →
      FileStateAt l J y.machine fp pos →
      Build.ReadArgs f v w k →
      y.machine.external = Build.pushed v (f.store v k) f.pc →
      (Ladder.trace P l.initial dsY).ending = .exhausted →
      atPrefix l dsY = y.machine →
      Agrees instrs.lifting y →
      Running y l.tid (freadTarget f w (Build.pushed v (f.store v k) f.pc)) →
      OnlyTask y.machine l.tid →
      (∀ {ds1 y1 out},
        LoopRegularPost l entry H₀ f dsY J y v w k fp pos ds1 y1 out →
        TokCont l entry ds1 y1.machine b) →
      TokCont l entry dsY y.machine (b + regularBudget)
  nullRead :
    ∀ {f : Build.Field} {dsY : List Decision} {J : HeapState} {y : State image}
      {v w : Regs} {k : KernelData} {fp : Ptr} {pos : Nat},
      (f = .score ∨ f = .piece) →
      0 < (f.size v).toNat → (f.size v).toNat ≤ 27 →
      f.dst v k = 0 →
      (Memory.space y.machine.external).mappingAt? 0 = none →
      f.file v = fp →
      Build.slot v = reg (atPrefix l entry) .rsp - 80 →
      Llama2c.word v 5 = reg (atPrefix l entry) .rsp + 8 + 368 →
      Llama2c.word v 53 = 0x418078 →
      v[22].get 1 = 0 →
      memLoad y.machine.external (reg (atPrefix l entry) .rsp - 80) 64 = f.pc →
      TokFrame l entry H₀ dsY J y.machine 80 →
      HeapAt l dsY J →
      AllocatorReplies.PhysicalFacts l y.machine →
      FileStateAt l J y.machine fp pos →
      Build.ReadArgs f v w k →
      y.machine.external = Build.pushed v (f.store v k) f.pc →
      (Ladder.trace P l.initial dsY).ending = .exhausted →
      atPrefix l dsY = y.machine →
      Agrees instrs.lifting y →
      Running y l.tid (freadTarget f w (Build.pushed v (f.store v k) f.pc)) →
      OnlyTask y.machine l.tid →
      TokCont l entry dsY y.machine nullBudget

end ProvableZdr.Llama2c.BuildTokenizer.Machine
