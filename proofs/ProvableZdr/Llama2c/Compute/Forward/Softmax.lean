import ProvableZdr.Llama2c.Compute.Forward.Scores
import ProvableZdr.Llama2c.Img.Evals63
import ProvableZdr.Llama2c.Img.Evals64
import ProvableZdr.Llama2c.Img.Evals65
import ProvableZdr.Llama2c.Img.Evals66
import ProvableZdr.Llama2c.Img.Evals67
import ProvableZdr.Llama2c.Img.Evals68
import ProvableZdr.Llama2c.Img.Evals69
import ProvableZdr.Llama2c.Img.Evals70
import ProvableZdr.Llama2c.Img.Evals71
import ProvableZdr.Llama2c.Img.Evals72
import ProvableZdr.Llama2c.Img.Evals73

namespace ProvableZdr.Llama2c.Compute.Forward.Softmax

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)

set_option maxRecDepth 16000
set_option maxHeartbeats 800000

variable {img : Image KernelData} {π : Placement} (lookup : img.func "forward" = some (ir π))
include lookup

/-- The weighted-value loop may update R15 while preserving the other saved registers. -/
def ClassifierKeep (v w : Regs) : Prop :=
  w[3] = v[3] ∧ w[4] = v[4] ∧ w[5] = v[5] ∧
  w[12] = v[12] ∧ w[13] = v[13] ∧ w[14] = v[14] ∧
  savedControls w = savedControls v

/-- The cache cursor blocks update RDI, RSI, and R12 while retaining the frame registers. -/
def CacheKeep (v w : Regs) : Prop :=
  w[3] = v[3] ∧ w[4] = v[4] ∧ w[14] = v[14] ∧ w[15] = v[15] ∧
  savedControls w = savedControls v

/-- The post-cache blocks additionally preserve the remaining scalar cursors. -/
def PostKeep (v w : Regs) : Prop :=
  w[3] = v[3] ∧ w[4] = v[4] ∧ w[5] = v[5] ∧ w[12] = v[12] ∧
  w[13] = v[13] ∧ w[15] = v[15] ∧ savedControls w = savedControls v

/-- The weight-loading epilogue keeps the stack pointer and return cursor. -/
def FrameKeep (v w : Regs) : Prop :=
  w[4] = v[4] ∧ w[15] = v[15] ∧ savedControls w = savedControls v

def outputCounterBranch (m : KernelData) (v : Regs) : Bool :=
  let m₁ := memStore m (Value.get 64 v[4] + 72)
    (memLoad m (Value.get 64 v[4] + 72) 32 + 1)
  !((cmpSpec (memLoad m₁ (memLoad m₁ (Value.get 64 v[4] + 56) 64 + 12) 32)
      (memLoad m₁ (Value.get 64 v[4] + 72) 32)).ZF ||
    (cmpSpec (memLoad m₁ (memLoad m₁ (Value.get 64 v[4] + 56) 64 + 12) 32)
      (memLoad m₁ (Value.get 64 v[4] + 72) 32)).SF !=
    (cmpSpec (memLoad m₁ (memLoad m₁ (Value.get 64 v[4] + 56) 64 + 12) 32)
      (memLoad m₁ (Value.get 64 v[4] + 72) 32)).OF)

def matmulStatusBad (v : Regs) : Bool :=
  (testFlags (BitVec.setWidth 32 (Value.get 64 v[12]) &&&
    BitVec.setWidth 32 (Value.get 64 v[12]))).ZF.getD false ||
  ((testFlags (BitVec.setWidth 32 (Value.get 64 v[12]) &&&
    BitVec.setWidth 32 (Value.get 64 v[12]))).SF.getD false !=
    (testFlags (BitVec.setWidth 32 (Value.get 64 v[12]) &&&
      BitVec.setWidth 32 (Value.get 64 v[12]))).OF.getD false)

def matmulStatusOne (v : Regs) : Bool :=
  (cmpSpec (BitVec.setWidth 32 (Value.get 64 v[12])) 1).ZF

def matmulRowDone (v : Regs) : Bool :=
  (cmpSpec (Value.get 64 v[14] - (Value.get 64 v[3] + 4)) 8).CF ||
  (cmpSpec (Value.get 64 v[14] - (Value.get 64 v[3] + 4)) 8).ZF

def matmulHeadDone (m : KernelData) (v : Regs) : Bool :=
  (cmpSpec (memLoad m (Value.get 64 v[4] + 192) 32) 2).CF ||
  (cmpSpec (memLoad m (Value.get 64 v[4] + 192) 32) 2).ZF

/-- After a score reduction, the branch with CF or ZF set enters the scalar square-root block
while preserving the scalar GPR frame. -/
theorem cfOrZf {m : KernelData} (v : Regs) (mx : MxcsrMasked v)
    (branch : ((ucomisFlags 32 (Value.get 32 v[39]) (0 : BitVec 128)
      (BitVec.setWidth 32 (Value.get 128 v[25]))).CF ||
      (ucomisFlags 32 (Value.get 32 v[39]) (0 : BitVec 128)
      (BitVec.setWidth 32 (Value.get 128 v[25]))).ZF) = true) :
    ∃ w, StepsLe img 4 (atBlock 57 (b57 π) v m) (atBlock 58 (b58 π) w m) ∧ Keep v w := by
  change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
  have run : ∃ w, (atBlock 57 (b57 π) v m).blockStep img =
      .next (atBlock 58 (b58 π) w m) ∧ Keep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b57_eval]
    simp only [mx, branch, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Thread.transfer_jump_local,
      Thread.enter_of_func lookup]
    refine ⟨?_, ?advance, ?_⟩
    case advance => rfl
    exact by scalar_keep_regs v
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 57).length ≤ 4), rest⟩

/-- Block 58 copies the score to the scalar square-root instruction and enters the
normalization loop while preserving the scalar GPR frame. -/
theorem sqrtEntry {m : KernelData} (v : Regs) (mx : MxcsrMasked v) :
    ∃ w, StepsLe img 4 (atBlock 58 (b58 π) v m) (atBlock 59 (b59 π) w m) ∧ Keep v w := by
  change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
  have run : ∃ w, (atBlock 58 (b58 π) v m).blockStep img =
      .next (atBlock 59 (b59 π) w m) ∧ Keep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b58_eval]
    simp only [mx, ↓reduceIte, Thread.transfer_jump_local, Thread.enter_of_func lookup]
    refine ⟨?_, ?advance, ?_⟩
    case advance => rfl
    exact by scalar_keep_regs v
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 58).length ≤ 4), rest⟩

/-- The release-sized attention dot product reaches the square-root phase when the
score comparison has CF or ZF set. -/
theorem scoreSqrt {m : KernelData} (v : Regs) {qbase kbase : BitVec 64}
    {layer pos time head : Nat}
    (l : layer < Spec.Llama2c.releaseConfig.nLayers) (p : pos < Spec.Llama2c.nSteps)
    (t : time ≤ pos) (h : head < Spec.Llama2c.releaseConfig.nHeads)
    (q : Readable m qbase (4 * Attention.kvDim))
    (k : Readable m kbase Attention.cacheBytes)
    (qp : word v 6 = qbase + BitVec.ofNat 64 (Attention.headOffset head))
    (kp : word v 1 = kbase + BitVec.ofNat 64
      (Attention.rowOffset layer time + Attention.headOffset head))
    (first : word v 0 = 0) (ending : word v 2 = 512)
    (size : word v 3 = 128) (mx : MxcsrMasked v)
    (branch : ∀ {u}, Scores.Registers v u →
      ((ucomisFlags 32 (Value.get 32 u[39]) (0 : BitVec 128)
        (BitVec.setWidth 32 (Value.get 128 u[25]))).CF ||
        (ucomisFlags 32 (Value.get 32 u[39]) (0 : BitVec 128)
          (BitVec.setWidth 32 (Value.get 128 u[25]))).ZF) = true) :
    ∃ w, StepsLe img 492 (Scores.atBlock 52 (b52 π) v m)
      (atBlock 59 (b59 π) w m) ∧ Keep v w := by
  obtain ⟨u, dot, regs⟩ := Scores.dot lookup v l p t h q k qp kp first ending size mx
  have mx' : MxcsrMasked u :=
    MxcsrMasked.of_saved regs.saved.2.2.2.2.2.2.2 mx
  obtain ⟨z, firstStep, keep⟩ := cfOrZf lookup u mx' (branch regs)
  have mx'' : MxcsrMasked z :=
    MxcsrMasked.of_saved keep.2.2.2.2.2.2.2 mx'
  obtain ⟨w, secondStep, finalKeep⟩ := sqrtEntry lookup z mx''
  exact ⟨w, (dot.trans firstStep).trans secondStep, regs.saved.trans (keep.trans finalKeep)⟩

/-- One normalization iteration divides the current score, stores the result, and selects the
next loop block. The destination cell is the four-byte slot addressed by the incoming R10. -/
theorem normalizeStep {m : KernelData} (v : Regs) (mx : MxcsrMasked v)
    (source : Readable m (word v 4 + 16) 8) (destination : Writable img.code m (word v 10) 4) :
    ∃ w n, StepsLe img 15 (atBlock 59 (b59 π) v m)
      (if word v 10 + 4 = word v 13 then atBlock 64 (b64 π) w n else atBlock 60 (b60 π) w n) ∧
      Keep v w ∧ KeptBytes m n [(word v 10, 4)] := by
  change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
  change Readable m (Value.get 64 v[4] + 16) 8 at source
  change Writable img.code m (Value.get 64 v[10]) 4 at destination
  have branch : ((cmpSpec (Value.get 64 v[10] + 4) (Value.get 64 v[13])).ZF = true) ↔
      word v 10 + 4 = word v 13 := by
    rw [cmpSpec_ZF, beq_iff_eq]
    rfl
  have run : ∃ w n, (atBlock 59 (b59 π) v m).blockStep img =
      .next (if word v 10 + 4 = word v 13 then atBlock 64 (b64 π) w n else atBlock 60 (b60 π) w n) ∧
      Keep v w ∧ KeptBytes m n [(word v 10, 4)] := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b59_eval]
    extract_lets
    simp only [source, destination, mx, propext branch, ↓reduceIte]
    by_cases last : word v 10 + 4 = word v 13
    · simp only [if_pos last]
      simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?_, ?move, ?_, ?_⟩
      case move => rfl
      · exact by scalar_keep_regs v
      · exact KeptBytes.store ..
    · simp only [if_neg last]
      simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?_, ?move, ?_, ?_⟩
      case move => rfl
      · exact by scalar_keep_regs v
      · exact KeptBytes.store ..
  obtain ⟨w, n, move, rest, frame⟩ := run
  exact ⟨w, n, StepsLe.blockAt lookup move (by decide : max 1 (counts 59).length ≤ 15), rest, frame⟩

/-- Clearing the accumulator selects the score loop when the attention width remains, and the
zeroing path when the width counter is exhausted. -/
theorem normalizeClear {m : KernelData} (v : Regs) :
    ∃ w, StepsLe img 8 (atBlock 60 (b60 π) v m)
      (if ((testFlags (BitVec.setWidth 32 (Value.get 64 v[3]) &&&
          BitVec.setWidth 32 (Value.get 64 v[3]))).ZF.getD false ||
          (testFlags (BitVec.setWidth 32 (Value.get 64 v[3]) &&&
            BitVec.setWidth 32 (Value.get 64 v[3]))).SF.getD false !=
          (testFlags (BitVec.setWidth 32 (Value.get 64 v[3]) &&&
            BitVec.setWidth 32 (Value.get 64 v[3]))).OF.getD false) = true then
        atBlock 59 (b59 π) w m else atBlock 61 (b61 π) w m) ∧
      Keep v w := by
  let cond : Prop := ((testFlags (BitVec.setWidth 32 (Value.get 64 v[3]) &&&
      BitVec.setWidth 32 (Value.get 64 v[3]))).ZF.getD false ||
      (testFlags (BitVec.setWidth 32 (Value.get 64 v[3]) &&&
        BitVec.setWidth 32 (Value.get 64 v[3]))).SF.getD false !=
      (testFlags (BitVec.setWidth 32 (Value.get 64 v[3]) &&&
        BitVec.setWidth 32 (Value.get 64 v[3]))).OF.getD false) = true
  have run : ∃ w, (atBlock 60 (b60 π) v m).blockStep img =
      .next (if cond then
        atBlock 59 (b59 π) w m else atBlock 61 (b61 π) w m) ∧
      Keep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b60_eval]
    dsimp only [cond]
    by_cases zero : ((testFlags (BitVec.setWidth 32 (Value.get 64 v[3]) &&&
        BitVec.setWidth 32 (Value.get 64 v[3]))).ZF.getD false ||
        (testFlags (BitVec.setWidth 32 (Value.get 64 v[3]) &&&
          BitVec.setWidth 32 (Value.get 64 v[3]))).SF.getD false !=
        (testFlags (BitVec.setWidth 32 (Value.get 64 v[3]) &&&
          BitVec.setWidth 32 (Value.get 64 v[3]))).OF.getD false) = true
    · simp only [if_pos zero]
      simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      · exact by scalar_keep_regs v
    · simp only [if_neg zero]
      simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      · exact by scalar_keep_regs v
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 60).length ≤ 8), rest⟩

/-- The counter test sends the normalization phase back to its store or into the zeroed
accumulator path. -/
theorem normalizeTest {m : KernelData} (v : Regs)
    (read : Readable m (word v 4 + 40) 4) :
    ∃ w, StepsLe img 5 (atBlock 61 (b61 π) v m)
      (if (!((cmpSpec (memLoad m (Value.get 64 v[4] + 40) 32) (2 : BitVec 32)).CF ||
          (cmpSpec (memLoad m (Value.get 64 v[4] + 40) 32) (2 : BitVec 32)).ZF)) = true then
        atBlock 51 (b51 π) w m else atBlock 62 (b62 π) w m) ∧ Keep v w := by
  change Readable m (Value.get 64 v[4] + 40) 4 at read
  have run : ∃ w, (atBlock 61 (b61 π) v m).blockStep img =
      .next (if (!((cmpSpec (memLoad m (Value.get 64 v[4] + 40) 32) (2 : BitVec 32)).CF ||
          (cmpSpec (memLoad m (Value.get 64 v[4] + 40) 32) (2 : BitVec 32)).ZF)) = true then
        atBlock 51 (b51 π) w m else atBlock 62 (b62 π) w m) ∧ Keep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b61_eval]
    simp only [read, ↓reduceIte]
    by_cases above : (!((cmpSpec (memLoad m (Value.get 64 v[4] + 40) 32) (2 : BitVec 32)).CF ||
        (cmpSpec (memLoad m (Value.get 64 v[4] + 40) 32) (2 : BitVec 32)).ZF)) = true
    · simp only [if_pos above]
      simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      · exact by scalar_keep_regs v
    · simp only [if_neg above]
      simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      · exact by scalar_keep_regs v
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 61).length ≤ 5), rest⟩

/-- Clear the accumulator before the scalar tail of the query-key dot product. -/
theorem normalizeReset {m : KernelData} (v : Regs) :
    ∃ w, StepsLe img 6 (atBlock 62 (b62 π) v m) (atBlock 54 (b54 π) w m) ∧ Keep v w := by
  have run : ∃ w, (atBlock 62 (b62 π) v m).blockStep img =
      .next (atBlock 54 (b54 π) w m) ∧ Keep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b62_eval]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup]
    refine ⟨?_, ?move, ?_⟩
    case move => rfl
    · exact by scalar_keep_regs v
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 62).length ≤ 6), rest⟩

/-- Consume the first scalar query-key product and test the head width. -/
theorem weightedElement {m : KernelData} (v : Regs) (mx : MxcsrMasked v)
    (value : Readable m
      (word v 11 + (word v 7 + BitVec.signExtend 64 (BitVec.setWidth 32 (word v 0))) <<< 2) 4)
    (weight : Readable m
      (word v 15 + (BitVec.signExtend 64 (BitVec.setWidth 32 (word v 0)) + word v 14) <<< 2) 4) :
    ∃ w, StepsLe img 75 (atBlock 54 (b54 π) v m)
      (if ((cmpSpec (BitVec.setWidth 32 (Value.get 64 v[3]))
          (BitVec.setWidth 32 (Value.get 64 v[0] + 1))).ZF ||
          (cmpSpec (BitVec.setWidth 32 (Value.get 64 v[3]))
            (BitVec.setWidth 32 (Value.get 64 v[0] + 1))).SF !=
          (cmpSpec (BitVec.setWidth 32 (Value.get 64 v[3]))
            (BitVec.setWidth 32 (Value.get 64 v[0] + 1))).OF) = true then
        atBlock 57 (b57 π) w m else atBlock 55 (b55 π) w m) ∧ Keep v w := by
  change Readable m
      (Value.get 64 v[11] + (Value.get 64 v[7] +
        BitVec.signExtend 64 (BitVec.setWidth 32 (Value.get 64 v[0]))) <<< 2) 4 at value
  change Readable m
      (Value.get 64 v[15] + (BitVec.signExtend 64 (BitVec.setWidth 32 (Value.get 64 v[0])) +
        Value.get 64 v[14]) <<< 2) 4 at weight
  change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
  have run : ∃ w, (atBlock 54 (b54 π) v m).blockStep img =
      .next (if ((cmpSpec (BitVec.setWidth 32 (Value.get 64 v[3]))
          (BitVec.setWidth 32 (Value.get 64 v[0] + 1))).ZF ||
          (cmpSpec (BitVec.setWidth 32 (Value.get 64 v[3]))
            (BitVec.setWidth 32 (Value.get 64 v[0] + 1))).SF !=
          (cmpSpec (BitVec.setWidth 32 (Value.get 64 v[3]))
            (BitVec.setWidth 32 (Value.get 64 v[0] + 1))).OF) = true then
        atBlock 57 (b57 π) w m else atBlock 55 (b55 π) w m) ∧ Keep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b54_eval]
    extract_lets
    simp only [value, weight, mx, ↓reduceIte]
    by_cases branch : ((cmpSpec (BitVec.setWidth 32 (Value.get 64 v[3]))
        (BitVec.setWidth 32 (Value.get 64 v[0] + 1))).ZF ||
        (cmpSpec (BitVec.setWidth 32 (Value.get 64 v[3]))
          (BitVec.setWidth 32 (Value.get 64 v[0] + 1))).SF !=
        (cmpSpec (BitVec.setWidth 32 (Value.get 64 v[3]))
          (BitVec.setWidth 32 (Value.get 64 v[0] + 1))).OF) = true
    · simp only [if_pos branch]
      simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact by scalar_keep_regs v
    · simp only [if_neg branch]
      simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact by scalar_keep_regs v
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 54).length ≤ 75), rest⟩

/-- Consume the next scalar query-key product and test for a third element. -/
theorem weightedOdd {m : KernelData} (v : Regs) (mx : MxcsrMasked v)
    (value : Readable m
      (word v 15 + (word v 14 + BitVec.signExtend 64
        (BitVec.setWidth 32 (word v 2))) <<< 2) 4)
    (weight : Readable m
      (word v 11 + (BitVec.signExtend 64 (BitVec.setWidth 32 (word v 2)) +
        word v 7) <<< 2) 4) :
    ∃ w, StepsLe img 75 (atBlock 55 (b55 π) v m)
      (if ((cmpSpec (BitVec.setWidth 32 (Value.get 64 v[3]))
          (BitVec.setWidth 32 (Value.get 64 v[0]) + 2)).ZF ||
          (cmpSpec (BitVec.setWidth 32 (Value.get 64 v[3]))
            (BitVec.setWidth 32 (Value.get 64 v[0]) + 2)).SF !=
          (cmpSpec (BitVec.setWidth 32 (Value.get 64 v[3]))
            (BitVec.setWidth 32 (Value.get 64 v[0]) + 2)).OF) = true then
        atBlock 57 (b57 π) w m else atBlock 56 (b56 π) w m) ∧ Keep v w := by
  change Readable m
      (Value.get 64 v[15] + (Value.get 64 v[14] + BitVec.signExtend 64
        (BitVec.setWidth 32 (Value.get 64 v[2]))) <<< 2) 4 at value
  change Readable m
      (Value.get 64 v[11] + (BitVec.signExtend 64 (BitVec.setWidth 32
        (Value.get 64 v[2])) + Value.get 64 v[7]) <<< 2) 4 at weight
  change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
  have run : ∃ w, (atBlock 55 (b55 π) v m).blockStep img =
      .next (if ((cmpSpec (BitVec.setWidth 32 (Value.get 64 v[3]))
          (BitVec.setWidth 32 (Value.get 64 v[0]) + 2)).ZF ||
          (cmpSpec (BitVec.setWidth 32 (Value.get 64 v[3]))
            (BitVec.setWidth 32 (Value.get 64 v[0]) + 2)).SF !=
          (cmpSpec (BitVec.setWidth 32 (Value.get 64 v[3]))
            (BitVec.setWidth 32 (Value.get 64 v[0]) + 2)).OF) = true then
        atBlock 57 (b57 π) w m else atBlock 56 (b56 π) w m) ∧ Keep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b55_eval]
    extract_lets
    simp only [value, weight, mx, ↓reduceIte]
    by_cases branch : ((cmpSpec (BitVec.setWidth 32 (Value.get 64 v[3]))
        (BitVec.setWidth 32 (Value.get 64 v[0]) + 2)).ZF ||
        (cmpSpec (BitVec.setWidth 32 (Value.get 64 v[3]))
          (BitVec.setWidth 32 (Value.get 64 v[0]) + 2)).SF !=
        (cmpSpec (BitVec.setWidth 32 (Value.get 64 v[3]))
          (BitVec.setWidth 32 (Value.get 64 v[0]) + 2)).OF) = true
    · simp only [if_pos branch]
      simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact by scalar_keep_regs v
    · simp only [if_neg branch]
      simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact by scalar_keep_regs v
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 55).length ≤ 75), rest⟩

/-- Consume the final scalar query-key product and enter score scaling. -/
theorem weightedEven {m : KernelData} (v : Regs) (mx : MxcsrMasked v)
    (value : Readable m
      (word v 11 + (cbwSpec 64 (BitVec.setWidth 32 (word v 0)) +
        word v 7) <<< 2) 4)
    (weight : Readable m
      (word v 15 + (cbwSpec 64 (BitVec.setWidth 32 (word v 0)) +
        word v 14) <<< 2) 4) :
    ∃ w, StepsLe img 69 (atBlock 56 (b56 π) v m) (atBlock 57 (b57 π) w m) ∧
      Keep v w := by
  change Readable m
      (Value.get 64 v[11] + (cbwSpec 64 (BitVec.setWidth 32
        (Value.get 64 v[0])) + Value.get 64 v[7]) <<< 2) 4 at value
  change Readable m
      (Value.get 64 v[15] + (cbwSpec 64 (BitVec.setWidth 32
        (Value.get 64 v[0])) + Value.get 64 v[14]) <<< 2) 4 at weight
  change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
  have run : ∃ w, (atBlock 56 (b56 π) v m).blockStep img =
      .next (atBlock 57 (b57 π) w m) ∧ Keep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b56_eval]
    extract_lets
    simp only [value, weight, mx, ↓reduceIte]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup]
    refine ⟨?_, ?move, ?_⟩
    case move => rfl
    exact by scalar_keep_regs v
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 56).length ≤ 69), rest⟩

/-- The post-attention setup loads the output base and enters the maximum-value scan. -/
theorem outputBase {m : KernelData} (v : Regs)
    (read : Readable m (word v 4 + 152) 8) :
    ∃ w, StepsLe img 6 (atBlock 65 (b65 π) v m) (atBlock 66 (b66 π) w m) ∧
      Keep v w := by
  change Readable m (Value.get 64 v[4] + 152) 8 at read
  have run : ∃ w, (atBlock 65 (b65 π) v m).blockStep img =
      .next (atBlock 66 (b66 π) w m) ∧ Keep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b65_eval]
    simp only [read, ↓reduceIte, Thread.transfer_jump_local, Thread.enter_of_func lookup]
    refine ⟨?_, ?move, ?_⟩
    case move => rfl
    exact by scalar_keep_regs v
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 65).length ≤ 6), rest⟩

/-- The count check dispatches to the initialized scan or to its second branch. -/
theorem outputDispatch {m : KernelData} (v : Regs)
    (base : Readable m (word v 4 + 64) 8)
    (count : Readable m (word v 4 + 88) 4)
    (value : Readable m (memLoad m (word v 4 + 64) 64) 4) :
    ∃ w, StepsLe img 11 (atBlock 64 (b64 π) v m)
      (if ((cmpSpec (memLoad m (Value.get 64 v[4] + 88) 32) (1 : BitVec 32)).ZF ||
          (cmpSpec (memLoad m (Value.get 64 v[4] + 88) 32) (1 : BitVec 32)).SF !=
          (cmpSpec (memLoad m (Value.get 64 v[4] + 88) 32) (1 : BitVec 32)).OF) = true then
        atBlock 67 (b67 π) w m else atBlock 65 (b65 π) w m) ∧ Keep v w := by
  change Readable m (Value.get 64 v[4] + 64) 8 at base
  change Readable m (Value.get 64 v[4] + 88) 4 at count
  change Readable m (memLoad m (Value.get 64 v[4] + 64) 64) 4 at value
  let branch : Prop := ((cmpSpec (memLoad m (Value.get 64 v[4] + 88) 32) (1 : BitVec 32)).ZF ||
      (cmpSpec (memLoad m (Value.get 64 v[4] + 88) 32) (1 : BitVec 32)).SF !=
      (cmpSpec (memLoad m (Value.get 64 v[4] + 88) 32) (1 : BitVec 32)).OF) = true
  have run : ∃ w, (atBlock 64 (b64 π) v m).blockStep img =
      .next (if branch then atBlock 67 (b67 π) w m else atBlock 65 (b65 π) w m) ∧
      Keep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b64_eval]
    dsimp only [branch]
    simp only [base, count, value, ↓reduceIte]
    by_cases h : ((cmpSpec (memLoad m (Value.get 64 v[4] + 88) 32) (1 : BitVec 32)).ZF ||
        (cmpSpec (memLoad m (Value.get 64 v[4] + 88) 32) (1 : BitVec 32)).SF !=
        (cmpSpec (memLoad m (Value.get 64 v[4] + 88) 32) (1 : BitVec 32)).OF) = true
    · simp only [if_pos h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact by scalar_keep_regs v
    · simp only [if_neg h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact by scalar_keep_regs v
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 64).length ≤ 11), rest⟩


/-- The maximum scan consumes one output element and either repeats at the incremented
pointer or enters the exponential setup when the end pointer is reached. -/
theorem maxElement {m : KernelData} (v : Regs) (mx : MxcsrMasked v)
    (read : Readable m (word v 0 + 4) 4) :
    ∃ w, StepsLe img 20 (atBlock 66 (b66 π) v m)
      (if (!(cmpSpec (Value.get 64 v[2]) (Value.get 64 v[0] + 4)).ZF) = true then
        atBlock 66 (b66 π) w m else atBlock 67 (b67 π) w m) ∧ Keep v w := by
  change Readable m (Value.get 64 v[0] + 4) 4 at read
  change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
  have run : ∃ w, (atBlock 66 (b66 π) v m).blockStep img =
      .next (if (!(cmpSpec (Value.get 64 v[2]) (Value.get 64 v[0] + 4)).ZF) = true then
        atBlock 66 (b66 π) w m else atBlock 67 (b67 π) w m) ∧ Keep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b66_eval]
    extract_lets
    simp only [read, mx, ↓reduceIte]
    by_cases branch : (!(cmpSpec (Value.get 64 v[2]) (Value.get 64 v[0] + 4)).ZF) = true
    · simp only [if_pos branch, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact by scalar_keep_regs v
    · simp only [if_neg branch, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact by scalar_keep_regs v
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 66).length ≤ 20), rest⟩



/-- The initialized softmax path records the count and clears its accumulator before entering
one exponential iteration. -/
theorem expSetup {m : KernelData} (v : Regs)
    (base : Readable m (word v 4 + 64) 8)
    (count : Writable img.code m (word v 4 + 80) 4)
    (scratch : Writable img.code m (word v 4 + 24) 4) :
    ∃ w n, StepsLe img 12 (atBlock 67 (b67 π) v m) (atBlock 68 (b68 π) w n) ∧
      KeptBytes m n [(word v 4 + 80, 4), (word v 4 + 24, 4)] := by
  change Readable m (Value.get 64 v[4] + 64) 8 at base
  change Writable img.code m (Value.get 64 v[4] + 80) 4 at count
  change Writable img.code m (Value.get 64 v[4] + 24) 4 at scratch
  have run : ∃ w n, (atBlock 67 (b67 π) v m).blockStep img =
      .next (atBlock 68 (b68 π) w n) ∧
        KeptBytes m n [(word v 4 + 80, 4), (word v 4 + 24, 4)] := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b67_eval]
    simp only [base, count, scratch, writable_memStore_iff, ↓reduceIte,
      Thread.transfer_jump_local, Thread.enter_of_func lookup]
    refine ⟨?_, ?_, ?move, ?_⟩
    case move => rfl
    exact (KeptBytes.store ..).trans (KeptBytes.store ..)
  obtain ⟨w, n, move, frame⟩ := run
  exact ⟨w, n, StepsLe.blockAt lookup move (by decide : max 1 (counts 67).length ≤ 12), frame⟩


/-- The exponential iteration forms the scalar argument, stores the next accumulator slot, and
transfers to the syscall-free `expf` callee. -/
theorem expCall {m : KernelData} (v : Regs) (mx : MxcsrMasked v)
    (input : Readable m (word v 3) 4)
    (maximum : Readable m (word v 4 + 24) 4)
    (scratch : Writable img.code m (word v 4 + 8) 4)
    (pushRet : Writable img.code m (word v 4 - 8) 8) :
    ∃ args, (atBlock 68 (b68 π) v m).blockStep img =
      .ofOption (Thread.enterFn img "expf" args
        (memStore (memStore m (word v 4 + 8) (movsStoreSpec 32 (Value.get 128 v[25])))
          (word v 4 - 8) (π.pc code 512))
        [.call "forward" 69 (some ⟨64, π.pc code 512⟩)]) ∧
      word args 4 = word v 4 - 8 ∧ savedControls args = savedControls v := by
  change Readable m (Value.get 64 v[3]) 4 at input
  change Readable m (Value.get 64 v[4] + 24) 4 at maximum
  change Writable img.code m (Value.get 64 v[4] + 8) 4 at scratch
  change Writable img.code m (Value.get 64 v[4] - 8) 8 at pushRet
  change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
  unfold atBlock
  rw [Thread.blockStep_enter lookup, b68_eval]
  simp only [input, maximum, scratch, writable_memStore_iff, pushRet, mx, ↓reduceIte,
    Thread.transfer_call_fn]
  refine ⟨?_, ?step, ?_, ?_⟩
  case step => rfl
  · exact rfl
  · exact savedControls_mxOr rfl rfl


/-- After `expf` returns, the result is added to the running denominator and the pointer test
selects the next exponential iteration or the tail of the scan. -/
theorem expAccumulate {m : KernelData} (v : Regs) (mx : MxcsrMasked v)
    (value : Readable m (word v 4 + 8) 4)
    (output : Writable img.code m (word v 3 - 4) 4) :
    ∃ w n, StepsLe img 17 (atBlock 69 (b69 π) v m)
      (if (!(cmpSpec (Value.get 64 v[13]) (Value.get 64 v[3])).ZF) = true then
        atBlock 68 (b68 π) w n else atBlock 70 (b70 π) w n) ∧ Keep v w ∧
      KeptBytes m n [(word v 3 - 4, 4)] := by
  change Readable m (Value.get 64 v[4] + 8) 4 at value
  change Writable img.code m (Value.get 64 v[3] - 4) 4 at output
  change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
  have run : ∃ w n, (atBlock 69 (b69 π) v m).blockStep img =
      .next (if (!(cmpSpec (Value.get 64 v[13]) (Value.get 64 v[3])).ZF) = true then
        atBlock 68 (b68 π) w n else atBlock 70 (b70 π) w n) ∧ Keep v w ∧
      KeptBytes m n [(word v 3 - 4, 4)] := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b69_eval]
    extract_lets
    simp only [value, output, writable_memStore_iff, mx, ↓reduceIte]
    by_cases branch : (!(cmpSpec (Value.get 64 v[13]) (Value.get 64 v[3])).ZF) = true
    · simp only [if_pos branch, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?_, ?move, ?_, ?_⟩
      case move => rfl
      · unfold Keep
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
        scalar_controls v
      · exact KeptBytes.store ..
    · simp only [if_neg branch, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?_, ?move, ?_, ?_⟩
      case move => rfl
      · unfold Keep
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
        scalar_controls v
      · exact KeptBytes.store ..
  obtain ⟨w, n, move, rest, frame⟩ := run
  exact ⟨w, n, StepsLe.blockAt lookup move (by decide : max 1 (counts 69).length ≤ 17), rest, frame⟩


/-- The completed exponential scan loads its phase counters and dispatches into the next
normalization phase. -/
theorem expTail {m : KernelData} (v : Regs)
    (phase : Readable m (word v 4 + 76) 4)
    (count : Readable m (word v 4 + 80) 4) :
    ∃ w, StepsLe img 8 (atBlock 70 (b70 π) v m)
      (if ((cmpSpec (memLoad m (Value.get 64 v[4] + 76) 32) (2 : BitVec 32)).CF ||
          (cmpSpec (memLoad m (Value.get 64 v[4] + 76) 32) (2 : BitVec 32)).ZF) = true then
        atBlock 163 (b163 π) w m else atBlock 71 (b71 π) w m) := by
  change Readable m (Value.get 64 v[4] + 76) 4 at phase
  change Readable m (Value.get 64 v[4] + 80) 4 at count
  have target63 : (ir π).blocks 163 = some (b163 π) := by rfl
  have target71 : (ir π).blocks 71 = some (b71 π) := by rfl
  let branch : Prop := ((cmpSpec (memLoad m (Value.get 64 v[4] + 76) 32) (2 : BitVec 32)).CF ||
      (cmpSpec (memLoad m (Value.get 64 v[4] + 76) 32) (2 : BitVec 32)).ZF) = true
  have run : ∃ w, (atBlock 70 (b70 π) v m).blockStep img =
      .next (if branch then atBlock 163 (b163 π) w m else atBlock 71 (b71 π) w m) := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b70_eval]
    dsimp only [branch]
    simp only [phase, count, ↓reduceIte]
    by_cases h : ((cmpSpec (memLoad m (Value.get 64 v[4] + 76) 32) (2 : BitVec 32)).CF ||
        (cmpSpec (memLoad m (Value.get 64 v[4] + 76) 32) (2 : BitVec 32)).ZF) = true
    · simp only [if_pos h, Thread.transfer_jump_local, Thread.enter_of_func lookup, target63, target71,
        Option.map_some, Thread.Outcome.ofOption_some]
      refine ⟨?_, ?move⟩
      case move => rfl
    · simp only [if_neg h, Thread.transfer_jump_local, Thread.enter_of_func lookup, target63, target71,
        Option.map_some, Thread.Outcome.ofOption_some]
      refine ⟨?_, ?move⟩
      case move => rfl
  obtain ⟨w, move⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 70).length ≤ 8)⟩


/-- Reload the score pointer and its bound for the vector division loop. -/
theorem expRestart {m : KernelData} (v : Regs)
    (base : Readable m (word v 4 + 64) 8)
    (weights : Readable m (word v 4 + 160) 8) :
    ∃ w, StepsLe img 12 (atBlock 71 (b71 π) v m) (atBlock 72 (b72 π) w m) ∧
      Keep v w := by
  change Readable m (Value.get 64 v[4] + 64) 8 at base
  change Readable m (Value.get 64 v[4] + 160) 8 at weights
  have target72 : (ir π).blocks 72 = some (b72 π) := by
    simp only [ir, blockTable, Table.reduceGet?]
  have run : ∃ w, (atBlock 71 (b71 π) v m).blockStep img =
      .next (atBlock 72 (b72 π) w m) ∧ Keep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b71_eval]
    simp only [base, weights, ↓reduceIte, Thread.transfer_jump_local, Thread.enter_of_func lookup, target72,
      Option.map_some, Thread.Outcome.ofOption_some]
    refine ⟨?_, ?move, ?_⟩
    case move => rfl
    exact by scalar_keep_regs v
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 71).length ≤ 12), rest⟩


/-- A vector normalization iteration divides four scores in place and continues with the
next vector or the scalar tail. -/
theorem normalizeVector {m : KernelData} (v : Regs) (mx : MxcsrMasked v)
    (source : Readable m (word v 0) 16)
    (destination : Writable img.code m (word v 0) 16) :
    ∃ w n, StepsLe img 17 (atBlock 72 (b72 π) v m)
      (if (!(cmpSpec (Value.get 64 v[0] + 16) (Value.get 64 v[2])).ZF) = true then
        atBlock 72 (b72 π) w n else atBlock 73 (b73 π) w n) ∧ Keep v w ∧
      KeptBytes m n [(word v 0, 16)] := by
  change Readable m (Value.get 64 v[0]) 16 at source
  change Writable img.code m (Value.get 64 v[0]) 16 at destination
  change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
  have target72 : (ir π).blocks 72 = some (b72 π) := by
    simp only [ir, blockTable, Table.reduceGet?]
  have target73 : (ir π).blocks 73 = some (b73 π) := by
    simp only [ir, blockTable, Table.reduceGet?]
  have run : ∃ w n, (atBlock 72 (b72 π) v m).blockStep img =
      .next (if (!(cmpSpec (Value.get 64 v[0] + 16) (Value.get 64 v[2])).ZF) = true then
        atBlock 72 (b72 π) w n else atBlock 73 (b73 π) w n) ∧ Keep v w ∧
      KeptBytes m n [(word v 0, 16)] := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b72_eval]
    extract_lets
    simp only [source, destination, mx, writable_memStore_iff, ↓reduceIte]
    by_cases branch : (!(cmpSpec (Value.get 64 v[0] + 16) (Value.get 64 v[2])).ZF) = true
    · simp only [if_pos branch, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      rw [target72]
      simp only [Option.map_some, Thread.Outcome.ofOption_some]
      refine ⟨?_, ?_, ?move, ?_, ?_⟩
      case move => rfl
      · exact by scalar_keep_regs v
      · exact KeptBytes.store ..
    · simp only [if_neg branch, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      rw [target73]
      simp only [Option.map_some, Thread.Outcome.ofOption_some]
      refine ⟨?_, ?_, ?move, ?_, ?_⟩
      case move => rfl
      · exact by scalar_keep_regs v
      · exact KeptBytes.store ..
  obtain ⟨w, n, move, rest, frame⟩ := run
  exact ⟨w, n, StepsLe.blockAt lookup move (by decide : max 1 (counts 72).length ≤ 17), rest, frame⟩


/-- The scalar tail preparation aligns the output pointer and dispatches according to the
remainder of the number of entries. -/
theorem normalizeTailPrep {m : KernelData} (v : Regs)
    (count : Readable m (word v 4 + 88) 4) :
    ∃ w, StepsLe img 20 (atBlock 73 (b73 π) v m)
      (if (andFlags (memLoad m (Value.get 64 v[4] + 88) 32 &&& 3)).ZF.getD false = true then
        atBlock 78 (b78 π) w m else atBlock 74 (b74 π) w m) ∧ Keep v w := by
  change Readable m (Value.get 64 v[4] + 88) 4 at count
  have target74 : (ir π).blocks 74 = some (b74 π) := by rfl
  have target78 : (ir π).blocks 78 = some (b78 π) := by rfl
  let branch : Prop :=
      (andFlags (memLoad m (Value.get 64 v[4] + 88) 32 &&& 3)).ZF.getD false = true
  have run : ∃ w, (atBlock 73 (b73 π) v m).blockStep img =
      .next (if branch then atBlock 78 (b78 π) w m else atBlock 74 (b74 π) w m) ∧ Keep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b73_eval]
    dsimp only [branch]
    simp only [count, ↓reduceIte]
    by_cases h : (andFlags (memLoad m (Value.get 64 v[4] + 88) 32 &&& 3)).ZF.getD false = true
    · simp only [if_pos h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      rw [target78]
      simp only [Option.map_some, Thread.Outcome.ofOption_some]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact by scalar_keep_regs v
    · simp only [if_neg h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      rw [target74]
      simp only [Option.map_some, Thread.Outcome.ofOption_some]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact by scalar_keep_regs v
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 73).length ≤ 20), rest⟩


/-- The tail compares the aligned remainder with the saved phase boundary and selects the
vector or scalar normalization loop. -/
theorem normalizeTailDispatch {m : KernelData} (v : Regs)
    (phase : Readable m (word v 4 + 76) 4)
    (count : Readable m (word v 4 + 88) 4) :
    ∃ w, StepsLe img 20 (atBlock 74 (b74 π) v m)
      (if (cmpSpec (memLoad m (Value.get 64 v[4] + 76) 32) (BitVec.setWidth 32 (Value.get 64 v[0]))).ZF = true then
        atBlock 77 (b77 π) w m else atBlock 75 (b75 π) w m) ∧ Keep v w := by
  change Readable m (Value.get 64 v[4] + 76) 4 at phase
  change Readable m (Value.get 64 v[4] + 88) 4 at count
  have target75 : (ir π).blocks 75 = some (b75 π) := by rfl
  have target77 : (ir π).blocks 77 = some (b77 π) := by rfl
  let branch : Prop :=
      (cmpSpec (memLoad m (Value.get 64 v[4] + 76) 32) (BitVec.setWidth 32 (Value.get 64 v[0]))).ZF = true
  have run : ∃ w, (atBlock 74 (b74 π) v m).blockStep img =
      .next (if branch then atBlock 77 (b77 π) w m else atBlock 75 (b75 π) w m) ∧ Keep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b74_eval]
    dsimp only [branch]
    simp only [phase, count, ↓reduceIte]
    by_cases h : (cmpSpec (memLoad m (Value.get 64 v[4] + 76) 32) (BitVec.setWidth 32 (Value.get 64 v[0]))).ZF = true
    · simp only [if_pos h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      rw [target77]
      simp only [Option.map_some, Thread.Outcome.ofOption_some]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact by scalar_keep_regs v
    · simp only [if_neg h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      rw [target75]
      simp only [Option.map_some, Thread.Outcome.ofOption_some]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact by scalar_keep_regs v
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 74).length ≤ 20), rest⟩


/-- The scalar remainder divides one score in place and reaches the final memset phase. -/
theorem normalizeScalar {m : KernelData} (v : Regs) (mx : MxcsrMasked v)
    (base : Readable m (word v 4 + 64) 8)
    (source : Readable m
      (memLoad m (word v 4 + 64) 64 +
        (BitVec.signExtend 64 (BitVec.setWidth 32 (word v 2)) <<< 2)) 4)
    (destination : Writable img.code m
      (memLoad m (word v 4 + 64) 64 +
        (BitVec.signExtend 64 (BitVec.setWidth 32 (word v 2)) <<< 2)) 4) :
    ∃ w n, StepsLe img 20 (atBlock 77 (b77 π) v m) (atBlock 78 (b78 π) w n) ∧
      Keep v w ∧ KeptBytes m n
        [(memLoad m (word v 4 + 64) 64 +
          (BitVec.signExtend 64 (BitVec.setWidth 32 (word v 2)) <<< 2), 4)] := by
  change Readable m (Value.get 64 v[4] + 64) 8 at base
  change Readable m
    (memLoad m (Value.get 64 v[4] + 64) 64 +
      (BitVec.signExtend 64 (BitVec.setWidth 32 (Value.get 64 v[2])) <<< 2)) 4 at source
  change Writable img.code m
    (memLoad m (Value.get 64 v[4] + 64) 64 +
      (BitVec.signExtend 64 (BitVec.setWidth 32 (Value.get 64 v[2])) <<< 2)) 4 at destination
  change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
  have target78 : (ir π).blocks 78 = some (b78 π) := by rfl
  have run : ∃ w n, (atBlock 77 (b77 π) v m).blockStep img =
      .next (atBlock 78 (b78 π) w n) ∧ Keep v w ∧ KeptBytes m n
        [(memLoad m (Value.get 64 v[4] + 64) 64 +
          (BitVec.signExtend 64 (BitVec.setWidth 32 (Value.get 64 v[2])) <<< 2), 4)] := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b77_eval]
    extract_lets
    simp only [base, source, destination, mx, writable_memStore_iff, ↓reduceIte,
      Thread.transfer_jump_local, Thread.enter_of_func lookup]
    rw [target78]
    simp only [Option.map_some, Thread.Outcome.ofOption_some]
    refine ⟨?_, ?_, ?move, ?_, ?_⟩
    case move => rfl
    · exact by scalar_keep_regs v
    · exact KeptBytes.store ..
  obtain ⟨w, n, move, rest, frame⟩ := run
  exact ⟨w, n, StepsLe.blockAt lookup move (by decide : max 1 (counts 77).length ≤ 20), rest, frame⟩


/-- The even scalar tail advances the remainder index and re-enters the scalar divider. -/
theorem normalizeEven {m : KernelData} (v : Regs) :
    ∃ w, StepsLe img 8 (atBlock 76 (b76 π) v m) (atBlock 77 (b77 π) w m) ∧ Keep v w := by
  have target77 : (ir π).blocks 77 = some (b77 π) := by rfl
  have run : ∃ w, (atBlock 76 (b76 π) v m).blockStep img =
      .next (atBlock 77 (b77 π) w m) ∧ Keep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b76_eval]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup]
    rw [target77]
    simp only [Option.map_some, Thread.Outcome.ofOption_some]
    refine ⟨?_, ?move, ?_⟩
    case move => rfl
    exact by scalar_keep_regs v
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 76).length ≤ 8), rest⟩


/-- A vector tail element divides one packed pair and dispatches on the remaining parity bit. -/
theorem normalizeOdd {m : KernelData} (v : Regs) (mx : MxcsrMasked v)
    (base : Readable m (word v 4 + 96) 8)
    (offset : Readable m (word v 4 + 104) 8)
    (source : Readable m
      (memLoad m (word v 4 + 96) 64 +
        ((word v 0 + memLoad m (word v 4 + 104) 64) <<< 2)) 8)
    (destination : Writable img.code m
      (memLoad m (word v 4 + 96) 64 +
        ((word v 0 + memLoad m (word v 4 + 104) 64) <<< 2)) 8)
    (coeff : Readable m
      (π.pc code 548 + 7 + (π.rel32 code 14).signExtend 64) 8) :
    ∃ w n, StepsLe img 40 (atBlock 75 (b75 π) v m)
      (if (testFlags (BitVec.setWidth 8 (Value.get 64 v[1]) &&& 1)).ZF.getD false = true then
        atBlock 78 (b78 π) w n else atBlock 76 (b76 π) w n) ∧ Keep v w ∧
      KeptBytes m n
        [(memLoad m (word v 4 + 96) 64 +
          ((word v 0 + memLoad m (word v 4 + 104) 64) <<< 2), 8)] := by
  change Readable m (Value.get 64 v[4] + 96) 8 at base
  change Readable m (Value.get 64 v[4] + 104) 8 at offset
  change Readable m
    (memLoad m (Value.get 64 v[4] + 96) 64 +
      ((Value.get 64 v[0] + memLoad m (Value.get 64 v[4] + 104) 64) <<< 2)) 8 at source
  change Writable img.code m
    (memLoad m (Value.get 64 v[4] + 96) 64 +
      ((Value.get 64 v[0] + memLoad m (Value.get 64 v[4] + 104) 64) <<< 2)) 8 at destination
  change Readable m
    (π.pc code 548 + 7 + (π.rel32 code 14).signExtend 64) 8 at coeff
  change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
  have target76 : (ir π).blocks 76 = some (b76 π) := by rfl
  have target78 : (ir π).blocks 78 = some (b78 π) := by rfl
  let branch : Prop :=
      (testFlags (BitVec.setWidth 8 (Value.get 64 v[1]) &&& 1)).ZF.getD false = true
  have run : ∃ w n, (atBlock 75 (b75 π) v m).blockStep img =
      .next (if branch then atBlock 78 (b78 π) w n else atBlock 76 (b76 π) w n) ∧ Keep v w ∧
      KeptBytes m n
        [(memLoad m (Value.get 64 v[4] + 96) 64 +
          ((Value.get 64 v[0] + memLoad m (Value.get 64 v[4] + 104) 64) <<< 2), 8)] := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b75_eval]
    extract_lets
    simp only [base, offset, source, destination, coeff, mx, writable_memStore_iff,
      image_code, ↓reduceIte]
    dsimp only [branch]
    by_cases h : (testFlags (BitVec.setWidth 8 (Value.get 64 v[1]) &&& 1)).ZF.getD false = true
    · simp only [if_pos h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      rw [target78]
      simp only [Option.map_some, Thread.Outcome.ofOption_some]
      refine ⟨?_, ?_, ?move, ?_, ?_⟩
      case move => rfl
      · exact by scalar_keep_regs v
      · exact KeptBytes.store ..
    · simp only [if_neg h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      rw [target76]
      simp only [Option.map_some, Thread.Outcome.ofOption_some]
      refine ⟨?_, ?_, ?move, ?_, ?_⟩
      case move => rfl
      · exact by scalar_keep_regs v
      · exact KeptBytes.store ..
  obtain ⟨w, n, move, rest, frame⟩ := run
  exact ⟨w, n, StepsLe.blockAt lookup move (by decide : max 1 (counts 75).length ≤ 40), rest, frame⟩

end ProvableZdr.Llama2c.Compute.Forward.Softmax

namespace ProvableZdr.Llama2c.Compute.Forward.Softmax

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)

variable {img : Image KernelData} {π : Placement} (lookup : img.func "forward" = some (ir π))
include lookup

/-- The normalization tail reaches the release `memset` call after its two scratch stores. -/
theorem memsetCall {m : KernelData} (v : Regs)
    (stack56 : Readable m (word v 4 + 56) 8)
    (stack32 : Readable m (word v 4 + 32) 8)
    (scratch8 : Writable img.code m (word v 4 + 8) 8)
    (loaded144 : Readable (memStore m (word v 4 + 8) (word v 9))
      (memLoad m (word v 4 + 56) 64 + 144) 8)
    (scratch24 : Writable img.code
      (memStore m (word v 4 + 8) (word v 9)) (word v 4 + 24) 8)
    (pushRet : Writable img.code
      (memStore (memStore m (word v 4 + 8) (word v 9)) (word v 4 + 24)
        (memLoad (memStore m (word v 4 + 8) (word v 9))
          (memLoad m (word v 4 + 56) 64 + 144) 64))
      (word v 4 - 8) 8) :
    ∃ args, (atBlock 78 (b78 π) v m).blockStep img =
      .ofOption (Thread.enterFn img "memset" args
        (memStore
          (memStore
            (memStore m (word v 4 + 8) (Value.get 64 v[9]))
            (word v 4 + 24)
            (memLoad (memStore m (word v 4 + 8) (Value.get 64 v[9]))
              (memLoad m (word v 4 + 56) 64 + 144) 64))
          (word v 4 - 8) (π.pc code 574))
        [.call "forward" 79 (some ⟨64, π.pc code 574⟩)]) := by
  change Readable m (Value.get 64 v[4] + 56) 8 at stack56
  change Readable m (Value.get 64 v[4] + 32) 8 at stack32
  change Writable img.code m (Value.get 64 v[4] + 8) 8 at scratch8
  change Readable (memStore m (Value.get 64 v[4] + 8) (Value.get 64 v[9]))
    (memLoad m (Value.get 64 v[4] + 56) 64 + 144) 8 at loaded144
  change Writable img.code (memStore m (Value.get 64 v[4] + 8) (Value.get 64 v[9]))
    (Value.get 64 v[4] + 24) 8 at scratch24
  change Writable img.code
    (memStore (memStore m (Value.get 64 v[4] + 8) (Value.get 64 v[9]))
      (Value.get 64 v[4] + 24)
      (memLoad (memStore m (Value.get 64 v[4] + 8) (Value.get 64 v[9]))
        (memLoad m (Value.get 64 v[4] + 56) 64 + 144) 64))
    (Value.get 64 v[4] - 8) 8 at pushRet
  unfold atBlock
  rw [Thread.blockStep_enter lookup, b78_eval]
  simp only [stack56, stack32, scratch8, loaded144, scratch24, pushRet,
    writable_memStore_iff, Thread.transfer_call_fn, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- After clearing the head output, test whether to accumulate cached values. -/
theorem postMemsetDispatch {m : KernelData} (v : Regs)
    (stack : Readable m (word v 4 + 8) 8)
    (output : Readable m (word v 15 + 256) 8) :
    ∃ w, StepsLe img 8 (atBlock 79 (b79 π) v m)
      (if (((testFlags (BitVec.setWidth 32 (Value.get 64 v[3]) &&&
          BitVec.setWidth 32 (Value.get 64 v[3]))).ZF.getD false ||
          (testFlags (BitVec.setWidth 32 (Value.get 64 v[3]) &&&
            BitVec.setWidth 32 (Value.get 64 v[3]))).SF.getD false !=
          (testFlags (BitVec.setWidth 32 (Value.get 64 v[3]) &&&
            BitVec.setWidth 32 (Value.get 64 v[3]))).OF.getD false)) = true then
        atBlock 97 (b97 π) w m else atBlock 80 (b80 π) w m) ∧ Keep v w := by
  change Readable m (Value.get 64 v[4] + 8) 8 at stack
  change Readable m (Value.get 64 v[15] + 256) 8 at output
  let branch : Prop :=
    (((testFlags (BitVec.setWidth 32 (Value.get 64 v[3]) &&&
      BitVec.setWidth 32 (Value.get 64 v[3]))).ZF.getD false ||
      (testFlags (BitVec.setWidth 32 (Value.get 64 v[3]) &&&
        BitVec.setWidth 32 (Value.get 64 v[3]))).SF.getD false !=
      (testFlags (BitVec.setWidth 32 (Value.get 64 v[3]) &&&
        BitVec.setWidth 32 (Value.get 64 v[3]))).OF.getD false)) = true
  have run : ∃ w, (atBlock 79 (b79 π) v m).blockStep img =
      .next (if branch then atBlock 97 (b97 π) w m else atBlock 80 (b80 π) w m) ∧ Keep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b79_eval]
    dsimp only [branch]
    simp only [stack, output, ↓reduceIte]
    by_cases h : (((testFlags (BitVec.setWidth 32 (Value.get 64 v[3]) &&&
        BitVec.setWidth 32 (Value.get 64 v[3]))).ZF.getD false ||
        (testFlags (BitVec.setWidth 32 (Value.get 64 v[3]) &&&
          BitVec.setWidth 32 (Value.get 64 v[3]))).SF.getD false !=
        (testFlags (BitVec.setWidth 32 (Value.get 64 v[3]) &&&
          BitVec.setWidth 32 (Value.get 64 v[3]))).OF.getD false)) = true
    · simp only [if_pos h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact by scalar_keep_regs v
    · simp only [if_neg h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact by scalar_keep_regs v
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 79).length ≤ 8), rest⟩

/-- Set the value-cache pointer and vector bound for the first time step. -/
theorem classifierSetup {m : KernelData} (v : Regs)
    (read44 : Readable m (word v 4 + 44) 4)
    (read24 : Readable m (word v 4 + 24) 8) :
    ∃ w, StepsLe img 4 (atBlock 80 (b80 π) v m) (atBlock 81 (b81 π) w m) ∧ Keep v w := by
  have run : ∃ w, (atBlock 80 (b80 π) v m).blockStep img =
      .next (atBlock 81 (b81 π) w m) ∧ Keep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b80_eval]
    change Readable m (Value.get 64 v[4] + 44) 4 at read44
    change Readable m (Value.get 64 v[4] + 24) 8 at read24
    simp only [read44, read24, ↓reduceIte, Thread.transfer_jump_local,
      Thread.enter_of_func lookup]
    refine ⟨?_, ?move, ?_⟩
    case move => rfl
    exact by scalar_keep_regs v
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 80).length ≤ 4), rest⟩

/-- Load the attention weight and test for a single-float head. -/
theorem classifierLoad {m : KernelData} (v : Regs)
    (read : Readable m (word v 5) 4) :
    ∃ w, StepsLe img 5 (atBlock 81 (b81 π) v m)
      (if (cmpSpec (BitVec.setWidth 32 (Value.get 64 v[3])) (1 : BitVec 32)).ZF = true then
        atBlock 93 (b93 π) w m else atBlock 82 (b82 π) w m) ∧ Keep v w := by
  change Readable m (Value.get 64 v[5]) 4 at read
  let branch : Prop :=
    (cmpSpec (BitVec.setWidth 32 (Value.get 64 v[3])) (1 : BitVec 32)).ZF = true
  have run : ∃ w, (atBlock 81 (b81 π) v m).blockStep img =
      .next (if branch then atBlock 93 (b93 π) w m else atBlock 82 (b82 π) w m) ∧ Keep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b81_eval]
    dsimp only [branch]
    simp only [read, ↓reduceIte]
    by_cases h : (cmpSpec (BitVec.setWidth 32 (Value.get 64 v[3])) (1 : BitVec 32)).ZF = true
    · simp only [if_pos h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact by scalar_keep_regs v
    · simp only [if_neg h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact by scalar_keep_regs v
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 81).length ≤ 5), rest⟩

/-- Compare the input and output addresses for the vectorized value accumulation. -/
theorem classifierBound {m : KernelData} (v : Regs) :
    ∃ w, StepsLe img 6 (atBlock 82 (b82 π) v m)
      (if (((cmpSpec (Value.get 64 v[1] - (Value.get 64 v[0] + 4)) (8 : BitVec 64)).CF ||
          (cmpSpec (Value.get 64 v[1] - (Value.get 64 v[0] + 4)) (8 : BitVec 64)).ZF) = true) then
        atBlock 93 (b93 π) w m else atBlock 83 (b83 π) w m) ∧ Keep v w := by
  let branch : Prop :=
    ((cmpSpec (Value.get 64 v[1] - (Value.get 64 v[0] + 4)) (8 : BitVec 64)).CF ||
      (cmpSpec (Value.get 64 v[1] - (Value.get 64 v[0] + 4)) (8 : BitVec 64)).ZF) = true
  have run : ∃ w, (atBlock 82 (b82 π) v m).blockStep img =
      .next (if branch then atBlock 93 (b93 π) w m else atBlock 83 (b83 π) w m) ∧ Keep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b82_eval]
    dsimp only [branch]
    by_cases h : ((cmpSpec (Value.get 64 v[1] - (Value.get 64 v[0] + 4)) (8 : BitVec 64)).CF ||
        (cmpSpec (Value.get 64 v[1] - (Value.get 64 v[0] + 4)) (8 : BitVec 64)).ZF) = true
    · simp only [if_pos h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact by scalar_keep_regs v
    · simp only [if_neg h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact by scalar_keep_regs v
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 82).length ≤ 6), rest⟩

/-- Test the saved width bound before entering the four-float loop. -/
theorem classifierAlignment {m : KernelData} (v : Regs)
    (read : Readable m (word v 4 + 40) 4) :
    ∃ w, StepsLe img 4 (atBlock 83 (b83 π) v m)
      (if (((cmpSpec (memLoad m (Value.get 64 v[4] + 40) 32) (2 : BitVec 32)).CF ||
          (cmpSpec (memLoad m (Value.get 64 v[4] + 40) 32) (2 : BitVec 32)).ZF) = true) then
        atBlock 154 (b154 π) w m else atBlock 84 (b84 π) w m) ∧ Keep v w := by
  change Readable m (Value.get 64 v[4] + 40) 4 at read
  let branch : Prop :=
    ((cmpSpec (memLoad m (Value.get 64 v[4] + 40) 32) (2 : BitVec 32)).CF ||
      (cmpSpec (memLoad m (Value.get 64 v[4] + 40) 32) (2 : BitVec 32)).ZF) = true
  have run : ∃ w, (atBlock 83 (b83 π) v m).blockStep img =
      .next (if branch then atBlock 154 (b154 π) w m else atBlock 84 (b84 π) w m) ∧ Keep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b83_eval]
    dsimp only [branch]
    simp only [read, ↓reduceIte]
    by_cases h : ((cmpSpec (memLoad m (Value.get 64 v[4] + 40) 32) (2 : BitVec 32)).CF ||
        (cmpSpec (memLoad m (Value.get 64 v[4] + 40) 32) (2 : BitVec 32)).ZF) = true
    · simp only [if_pos h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact by scalar_keep_regs v
    · simp only [if_neg h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact by scalar_keep_regs v
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 83).length ≤ 4), rest⟩

/-- Broadcast the attention weight and clear the output offset. -/
theorem vectorClassifierSetup {m : KernelData} (v : Regs) :
    ∃ w, StepsLe img 10 (atBlock 84 (b84 π) v m) (atBlock 85 (b85 π) w m) ∧ Keep v w := by
  have run : ∃ w, (atBlock 84 (b84 π) v m).blockStep img =
      .next (atBlock 85 (b85 π) w m) ∧ Keep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b84_eval]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup]
    refine ⟨?_, ?move, ?_⟩
    case move => rfl
    exact by scalar_keep_regs v
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 84).length ≤ 10), rest⟩

/-- Accumulate four weighted cache values and advance the byte offset. -/
theorem classifierVector {m : KernelData} (v : Regs) (mx : MxcsrMasked v)
    (input : Readable m (word v 0 + word v 6) 16)
    (output : Readable m (word v 1 + word v 6) 16)
    (destination : Writable img.code m (word v 1 + word v 6) 16) :
    ∃ w n, StepsLe img 18 (atBlock 85 (b85 π) v m)
      (if (!(cmpSpec (word v 6 + 16) (word v 2)).ZF) = true then
        atBlock 85 (b85 π) w n else atBlock 86 (b86 π) w n) ∧
      Keep v w ∧ KeptBytes m n [(word v 1 + word v 6, 16)] := by
  change Readable m (Value.get 64 v[0] + Value.get 64 v[6]) 16 at input
  change Readable m (Value.get 64 v[1] + Value.get 64 v[6]) 16 at output
  change Writable img.code m (Value.get 64 v[1] + Value.get 64 v[6]) 16 at destination
  change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
  let branch : Prop := (!(cmpSpec (Value.get 64 v[6] + 16) (Value.get 64 v[2])).ZF) = true
  have run : ∃ w n, (atBlock 85 (b85 π) v m).blockStep img =
      .next (if branch then atBlock 85 (b85 π) w n else atBlock 86 (b86 π) w n) ∧
      Keep v w ∧ KeptBytes m n
        [(Value.get 64 v[1] + Value.get 64 v[6], 16)] := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b85_eval]
    extract_lets
    dsimp only [branch]
    simp only [input, output, mx, destination, ↓reduceIte]
    by_cases h : (!(cmpSpec (Value.get 64 v[6] + 16) (Value.get 64 v[2])).ZF) = true
    · simp only [if_pos h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?_, ?move, ?_, ?_⟩
      case move => rfl
      · exact by scalar_keep_regs v
      · exact KeptBytes.store ..
    · simp only [if_neg h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?_, ?move, ?_, ?_⟩
      case move => rfl
      · exact by scalar_keep_regs v
      · exact KeptBytes.store ..
  obtain ⟨w, n, move, rest, frame⟩ := run
  exact ⟨w, n, StepsLe.blockAt lookup move (by decide : max 1 (counts 85).length ≤ 18), rest, frame⟩

/-- The vector-tail mask either skips to the scalar tail or enters its comparison block. -/
theorem classifierMask {m : KernelData} (v : Regs) :
    ∃ w, StepsLe img 8 (atBlock 86 (b86 π) v m)
      (if (cmpSpec (BitVec.setWidth 32 (word v 3) &&& 4294967292)
          (BitVec.setWidth 32 (word v 3))).ZF = true then
        atBlock 91 (b91 π) w m else atBlock 87 (b87 π) w m) ∧ Keep v w := by
  let branch : Prop :=
    (cmpSpec (BitVec.setWidth 32 (Value.get 64 v[3]) &&& 4294967292)
      (BitVec.setWidth 32 (Value.get 64 v[3]))).ZF = true
  have run : ∃ w, (atBlock 86 (b86 π) v m).blockStep img =
      .next (if branch then atBlock 91 (b91 π) w m else atBlock 87 (b87 π) w m) ∧
      Keep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b86_eval]
    dsimp only [branch]
    by_cases h :
        (cmpSpec (BitVec.setWidth 32 (Value.get 64 v[3]) &&& 4294967292)
          (BitVec.setWidth 32 (Value.get 64 v[3]))).ZF = true
    · simp only [if_pos h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact by scalar_keep_regs v
    · simp only [if_neg h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact by scalar_keep_regs v
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 86).length ≤ 8), rest⟩

/-- The scalar-tail comparison selects the scalar reduction or the vector pair loop. -/
theorem classifierTailCompare {m : KernelData} (v : Regs) :
    ∃ w, StepsLe img 6 (atBlock 87 (b87 π) v m)
      (if (cmpSpec (BitVec.setWidth 32 (word v 3) - BitVec.setWidth 32 (word v 6)) 1).ZF = true then
        atBlock 90 (b90 π) w m else atBlock 88 (b88 π) w m) ∧ Keep v w := by
  let branch : Prop :=
    (cmpSpec (BitVec.setWidth 32 (Value.get 64 v[3]) - BitVec.setWidth 32 (Value.get 64 v[6])) 1).ZF = true
  have run : ∃ w, (atBlock 87 (b87 π) v m).blockStep img =
      .next (if branch then atBlock 90 (b90 π) w m else atBlock 88 (b88 π) w m) ∧
      Keep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b87_eval]
    dsimp only [branch]
    by_cases h :
        (cmpSpec (BitVec.setWidth 32 (Value.get 64 v[3]) - BitVec.setWidth 32 (Value.get 64 v[6])) 1).ZF = true
    · simp only [if_pos h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact by scalar_keep_regs v
    · simp only [if_neg h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact by scalar_keep_regs v
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 87).length ≤ 6), rest⟩

/-- Accumulate two weighted cache values in the output head. -/
theorem classifierPair {m : KernelData} (v : Regs) (mx : MxcsrMasked v)
    (input : Readable m (word v 11 + (word v 7 + word v 12) <<< 2) 8)
    (output : Readable m (word v 8 + (word v 7 + word v 14) <<< 2) 8)
    (destination : Writable img.code m (word v 8 + (word v 7 + word v 14) <<< 2) 8) :
    ∃ w n, StepsLe img 30 (atBlock 88 (b88 π) v m)
      (if (testFlags (BitVec.setWidth 8 (word v 10) &&& 1)).ZF.getD false = true then
        atBlock 91 (b91 π) w n else atBlock 89 (b89 π) w n) ∧
      ClassifierKeep v w ∧ KeptBytes m n
        [(word v 8 + (word v 7 + word v 14) <<< 2, 8)] := by
  change Readable m (Value.get 64 v[11] + (Value.get 64 v[7] + Value.get 64 v[12]) <<< 2) 8 at input
  change Readable m (Value.get 64 v[8] + (Value.get 64 v[7] + Value.get 64 v[14]) <<< 2) 8 at output
  change Writable img.code m (Value.get 64 v[8] + (Value.get 64 v[7] + Value.get 64 v[14]) <<< 2) 8 at destination
  change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
  let branch : Prop :=
    (testFlags (BitVec.setWidth 8 (Value.get 64 v[10]) &&& 1)).ZF.getD false = true
  have run : ∃ w n, (atBlock 88 (b88 π) v m).blockStep img =
      .next (if branch then atBlock 91 (b91 π) w n else atBlock 89 (b89 π) w n) ∧
      ClassifierKeep v w ∧ KeptBytes m n
        [(Value.get 64 v[8] + (Value.get 64 v[7] + Value.get 64 v[14]) <<< 2, 8)] := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b88_eval]
    extract_lets
    dsimp only [branch]
    simp only [input, output, mx, destination, ↓reduceIte]
    by_cases h : (testFlags (BitVec.setWidth 8 (Value.get 64 v[10]) &&& 1)).ZF.getD false = true
    · simp only [if_pos h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?_, ?move, ?_, ?_⟩
      case move => rfl
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by scalar_controls v⟩
      · exact KeptBytes.store ..
    · simp only [if_neg h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?_, ?move, ?_, ?_⟩
      case move => rfl
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by scalar_controls v⟩
      · exact KeptBytes.store ..
  obtain ⟨w, n, move, rest, frame⟩ := run
  exact ⟨w, n, StepsLe.blockAt lookup move (by decide : max 1 (counts 88).length ≤ 30), rest, frame⟩

/-- The vector pair tail updates the source offset and enters the scalar block. -/
theorem classifierPairTail {m : KernelData} (v : Regs) :
    ∃ w, StepsLe img 6 (atBlock 89 (b89 π) v m) (atBlock 90 (b90 π) w m) ∧
      ClassifierKeep v w := by
  have run : ∃ w, (atBlock 89 (b89 π) v m).blockStep img =
      .next (atBlock 90 (b90 π) w m) ∧ ClassifierKeep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b89_eval]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup]
    refine ⟨?_, ?move, ?_⟩
    case move => rfl
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by scalar_controls v⟩
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 89).length ≤ 6), rest⟩

/-- Accumulate the last weighted cache value for this time step. -/
theorem classifierScalar {m : KernelData} (v : Regs) (mx : MxcsrMasked v)
    (input : Readable m
      (word v 11 + (BitVec.signExtend 64 (BitVec.setWidth 32 (word v 6)) + word v 12) <<< 2) 4)
    (output : Readable m
      (word v 1 + BitVec.signExtend 64 (BitVec.setWidth 32 (word v 6)) <<< 2) 4)
    (destination : Writable img.code m
      (word v 1 + BitVec.signExtend 64 (BitVec.setWidth 32 (word v 6)) <<< 2) 4) :
    ∃ w n, StepsLe img 25 (atBlock 90 (b90 π) v m) (atBlock 91 (b91 π) w n) ∧
      ClassifierKeep v w ∧ KeptBytes m n
        [(word v 1 + BitVec.signExtend 64 (BitVec.setWidth 32 (word v 6)) <<< 2, 4)] := by
  change Readable m
    (Value.get 64 v[11] + (BitVec.signExtend 64 (BitVec.setWidth 32 (Value.get 64 v[6])) +
      Value.get 64 v[12]) <<< 2) 4 at input
  change Readable m
    (Value.get 64 v[1] + BitVec.signExtend 64 (BitVec.setWidth 32 (Value.get 64 v[6])) <<< 2) 4 at output
  change Writable img.code m
    (Value.get 64 v[1] + BitVec.signExtend 64 (BitVec.setWidth 32 (Value.get 64 v[6])) <<< 2) 4 at destination
  change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
  have run : ∃ w n, (atBlock 90 (b90 π) v m).blockStep img =
      .next (atBlock 91 (b91 π) w n) ∧ ClassifierKeep v w ∧ KeptBytes m n
        [(Value.get 64 v[1] + BitVec.signExtend 64 (BitVec.setWidth 32 (Value.get 64 v[6])) <<< 2, 4)] := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b90_eval]
    extract_lets
    simp only [input, output, mx, destination, ↓reduceIte,
      Thread.transfer_jump_local, Thread.enter_of_func lookup]
    refine ⟨?_, ?_, ?move, ?_, ?_⟩
    case move => rfl
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by scalar_controls v⟩
    · exact KeptBytes.store ..
  obtain ⟨w, n, move, rest, frame⟩ := run
  exact ⟨w, n, StepsLe.blockAt lookup move (by decide : max 1 (counts 90).length ≤ 25), rest, frame⟩

/-- Load the next attention weight and select vector or scalar accumulation. -/
theorem classifierCursor {m : KernelData} (v : Regs)
    (read : Readable m (word v 5) 4) :
    ∃ w, StepsLe img 8 (atBlock 92 (b92 π) v m)
      (if (!((cmpSpec (word v 1 - (word v 0 + 4)) 8).CF ||
          (cmpSpec (word v 1 - (word v 0 + 4)) 8).ZF)) = true then
        atBlock 83 (b83 π) w m else atBlock 93 (b93 π) w m) ∧ Keep v w := by
  change Readable m (Value.get 64 v[5]) 4 at read
  let branch : Prop :=
    (!((cmpSpec (Value.get 64 v[1] - (Value.get 64 v[0] + 4)) 8).CF ||
      (cmpSpec (Value.get 64 v[1] - (Value.get 64 v[0] + 4)) 8).ZF)) = true
  have run : ∃ w, (atBlock 92 (b92 π) v m).blockStep img =
      .next (if branch then atBlock 83 (b83 π) w m else atBlock 93 (b93 π) w m) ∧ Keep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b92_eval]
    dsimp only [branch]
    simp only [read, ↓reduceIte]
    by_cases h : (!((cmpSpec (Value.get 64 v[1] - (Value.get 64 v[0] + 4)) 8).CF ||
        (cmpSpec (Value.get 64 v[1] - (Value.get 64 v[0] + 4)) 8).ZF)) = true
    · simp only [if_pos h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact by scalar_keep_regs v
    · simp only [if_neg h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact by scalar_keep_regs v
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 92).length ≤ 8), rest⟩

/-- Clear the offset before scalar value accumulation. -/
theorem classifierZero {m : KernelData} (v : Regs) :
    ∃ w, StepsLe img 4 (atBlock 93 (b93 π) v m) (atBlock 94 (b94 π) w m) ∧ Keep v w := by
  have run : ∃ w, (atBlock 93 (b93 π) v m).blockStep img =
      .next (atBlock 94 (b94 π) w m) ∧ Keep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b93_eval]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup]
    refine ⟨?_, ?move, ?_⟩
    case move => rfl
    exact by scalar_keep_regs v
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 93).length ≤ 4), rest⟩

/-- Accumulate one weighted cache value in the scalar loop. -/
theorem classifierScalarStep {m : KernelData} (v : Regs) (mx : MxcsrMasked v)
    (input : Readable m (word v 0 + word v 6) 4)
    (output : Readable m (word v 1 + word v 6) 4)
    (destination : Writable img.code m (word v 1 + word v 6) 4)
    (loopOutput : Readable m (word v 1 + word v 6) 4)
    (loopDestination : Writable img.code m (word v 1 + word v 6) 4) :
    ∃ w n, StepsLe img 25 (atBlock 94 (b94 π) v m)
      (if (!(cmpSpec (word v 9) (word v 6 + 4)).ZF) = true then
        atBlock 94 (b94 π) w n else atBlock 95 (b95 π) w n) ∧
      Keep v w ∧ KeptBytes m n
        [(word v 1 + word v 6, 4)] := by
  change Readable m (Value.get 64 v[0] + Value.get 64 v[6]) 4 at input
  change Readable m (Value.get 64 v[1] + Value.get 64 v[6]) 4 at output
  change Writable img.code m (Value.get 64 v[1] + Value.get 64 v[6]) 4 at destination
  change Readable m (Value.get 64 v[1] + Value.get 64 v[6]) 4 at loopOutput
  change Writable img.code m (Value.get 64 v[1] + Value.get 64 v[6]) 4 at loopDestination
  change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
  have target94 : (ir π).blocks 94 = some (b94 π) := by rfl
  have target95 : (ir π).blocks 95 = some (b95 π) := by rfl
  let branch : Prop := (!(cmpSpec (Value.get 64 v[9]) (Value.get 64 v[6] + 4)).ZF) = true
  have run : ∃ w n, (atBlock 94 (b94 π) v m).blockStep img =
      .next (if branch then atBlock 94 (b94 π) w n else atBlock 95 (b95 π) w n) ∧
      Keep v w ∧ KeptBytes m n
        [(Value.get 64 v[1] + Value.get 64 v[6], 4)] := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b94_eval]
    extract_lets
    dsimp only [branch]
    simp only [input, output, destination, loopOutput, loopDestination, mx, ↓reduceIte]
    by_cases h : (!(cmpSpec (Value.get 64 v[9]) (Value.get 64 v[6] + 4)).ZF) = true
    · simp only [if_pos h]
      rw [Thread.transfer_jump_local, Thread.enter_of_blocks lookup (body := b94 π) rfl]
      refine ⟨?_, ?_, ?move, ?_, ?_⟩
      case move => rfl
      · exact by scalar_keep_regs v
      · exact KeptBytes.store ..
    · simp only [if_neg h]
      rw [Thread.transfer_jump_local, Thread.enter_of_blocks lookup (body := b95 π) rfl]
      refine ⟨?_, ?_, ?move, ?_, ?_⟩
      case move => rfl
      · exact by scalar_keep_regs v
      · exact KeptBytes.store ..
  obtain ⟨w, n, move, rest, frame⟩ := run
  exact ⟨w, n, StepsLe.blockAt lookup move (by decide : max 1 (counts 94).length ≤ 25), rest, frame⟩

/-- The cache cursor advances one row and dispatches to the reduction or scan continuation. -/
theorem cacheDispatch {m : KernelData} (v : Regs)
    (stack16 : Readable m (word v 4 + 16) 8)
    (stack48 : Readable m (word v 4 + 48) 8) :
    ∃ w, StepsLe img 12 (atBlock 91 (b91 π) v m)
      (if (cmpSpec (word v 13) (word v 5 + 4)).ZF = true then
        atBlock 97 (b97 π) w m else atBlock 92 (b92 π) w m) ∧ CacheKeep v w := by
  change Readable m (Value.get 64 v[4] + 16) 8 at stack16
  change Readable m (Value.get 64 v[4] + 48) 8 at stack48
  let branch : Prop := (cmpSpec (Value.get 64 v[13]) (Value.get 64 v[5] + 4)).ZF = true
  have run : ∃ w, (atBlock 91 (b91 π) v m).blockStep img =
      .next (if branch then atBlock 97 (b97 π) w m else atBlock 92 (b92 π) w m) ∧ CacheKeep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b91_eval]
    dsimp only [branch]
    simp only [stack16, stack48, ↓reduceIte]
    by_cases h : (cmpSpec (Value.get 64 v[13]) (Value.get 64 v[5] + 4)).ZF = true
    · simp only [if_pos h, Thread.transfer_jump_local,
        Thread.enter_of_blocks lookup (b := 97) (body := b97 π) rfl]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact ⟨rfl, rfl, rfl, rfl, by scalar_controls v⟩
    · simp only [if_neg h, Thread.transfer_jump_local,
        Thread.enter_of_blocks lookup (b := 92) (body := b92 π) rfl]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact ⟨rfl, rfl, rfl, rfl, by scalar_controls v⟩
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 91).length ≤ 12), rest⟩

/-- Advance the value-cache and score pointers after the scalar loop. -/
theorem cacheContinue {m : KernelData} (v : Regs)
    (stack16 : Readable m (word v 4 + 16) 8)
    (stack48 : Readable m (word v 4 + 48) 8) :
    ∃ w, StepsLe img 12 (atBlock 95 (b95 π) v m)
      (if (!(cmpSpec (word v 13) (word v 5 + 4)).ZF) = true then
        atBlock 81 (b81 π) w m else atBlock 96 (b96 π) w m) ∧ CacheKeep v w := by
  change Readable m (Value.get 64 v[4] + 16) 8 at stack16
  change Readable m (Value.get 64 v[4] + 48) 8 at stack48
  let branch : Prop := (!(cmpSpec (Value.get 64 v[13]) (Value.get 64 v[5] + 4)).ZF) = true
  have run : ∃ w, (atBlock 95 (b95 π) v m).blockStep img =
      .next (if branch then atBlock 81 (b81 π) w m else atBlock 96 (b96 π) w m) ∧ CacheKeep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b95_eval]
    dsimp only [branch]
    simp only [stack16, stack48, ↓reduceIte]
    by_cases h : (!(cmpSpec (Value.get 64 v[13]) (Value.get 64 v[5] + 4)).ZF) = true
    · simp only [if_pos h, Thread.transfer_jump_local,
        Thread.enter_of_blocks lookup (b := 81) (body := b81 π) rfl]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact ⟨rfl, rfl, rfl, rfl, by scalar_controls v⟩
    · simp only [if_neg h, Thread.transfer_jump_local,
        Thread.enter_of_blocks lookup (b := 96) (body := b96 π) rfl]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact ⟨rfl, rfl, rfl, rfl, by scalar_controls v⟩
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 95).length ≤ 12), rest⟩

/-- The empty reduction continuation enters block 97 without changing the frame. -/
theorem cacheFinish {m : KernelData} (v : Regs) :
    ∃ w, StepsLe img 3 (atBlock 96 (b96 π) v m) (atBlock 97 (b97 π) w m) ∧ CacheKeep v w := by
  have run : ∃ w, (atBlock 96 (b96 π) v m).blockStep img =
      .next (atBlock 97 (b97 π) w m) ∧ CacheKeep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b96_eval,
      Thread.transfer_jump_local, Thread.enter_of_blocks lookup (b := 97) (body := b97 π) rfl]
    refine ⟨?_, ?move, ?_⟩
    case move => rfl
    exact ⟨rfl, rfl, rfl, rfl, by scalar_controls v⟩
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 96).length ≤ 3), rest⟩

/-- Reload the residual pointer and embedding width for the output projection. -/
theorem weightEpilogue {m : KernelData} (v : Regs)
    (metadata : Readable m (word v 4 + 264) 8)
    (count : Readable m (word v 4 + 276) 4) :
    ∃ w, StepsLe img 8 (atBlock 98 (b98 π) v m) (atBlock 99 (b99 π) w m) ∧ FrameKeep v w := by
  change Readable m (Value.get 64 v[4] + 264) 8 at metadata
  change Readable m (Value.get 64 v[4] + 276) 4 at count
  have run : ∃ w, (atBlock 98 (b98 π) v m).blockStep img =
      .next (atBlock 99 (b99 π) w m) ∧ FrameKeep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b98_eval]
    simp only [metadata, count, ↓reduceIte,
      Thread.transfer_jump_local, Thread.enter_of_blocks lookup (b := 99) (body := b99 π) rfl]
    refine ⟨?_, ?move, ?_⟩
    case move => rfl
    exact ⟨rfl, rfl, by scalar_controls v⟩
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 98).length ≤ 8), rest⟩

/-- Save the live scalar and call quantize on the attention output. -/
theorem quantizeCall {m : KernelData} (v : Regs)
    (scale : Readable m (word v 4 + 112) 8)
    (weight : Readable m (word v 3 + 144) 8)
    (scratch : Writable img.code m (word v 4 + 8) 4)
    (pushRet : Writable img.code
      (memStore m (word v 4 + 8) (BitVec.setWidth 32 (word v 9))) (word v 4 - 8) 8) :
    ∃ args, (atBlock 99 (b99 π) v m).blockStep img =
      .ofOption (Thread.enterFn img "quantize" args
        (memStore
          (memStore m (word v 4 + 8) (BitVec.setWidth 32 (word v 9)))
          (word v 4 - 8) (π.pc code 684))
        [.call "forward" 100 (some ⟨64, π.pc code 684⟩)]) ∧
      word args 4 = word v 4 - 8 ∧ savedControls args = savedControls v := by
  change Readable m (Value.get 64 v[4] + 112) 8 at scale
  change Readable m (Value.get 64 v[3] + 144) 8 at weight
  change Writable img.code m (Value.get 64 v[4] + 8) 4 at scratch
  change Writable img.code
    (memStore m (Value.get 64 v[4] + 8) (BitVec.setWidth 32 (Value.get 64 v[9])))
    (Value.get 64 v[4] - 8) 8 at pushRet
  unfold atBlock
  rw [Thread.blockStep_enter lookup, b99_eval]
  simp only [scale, weight, scratch, pushRet, writable_memStore_iff,
    Thread.transfer_call_fn, ↓reduceIte]
  refine ⟨?_, ?step, ?_, ?_⟩
  case step => rfl
  · exact rfl
  · exact by scalar_controls v

/-- Block 100 prepares the attention output projection and calls `matmul`. -/
theorem matmulCall {m : KernelData} (v : Regs)
    (weight : Readable m (word v 3 + 152) 8)
    (input : Readable m (word v 4 + 208) 8)
    (output : Readable m (word v 3 + 88) 8)
    (pushRet : Writable img.code m (word v 4 - 8) 8) :
    ∃ args, (atBlock 100 (b100 π) v m).blockStep img =
      .ofOption (Thread.enterFn img "matmul" args
        (memStore m (word v 4 - 8) (π.pc code 693))
        [.call "forward" 101 (some ⟨64, π.pc code 693⟩)]) ∧
      word args 4 = word v 4 - 8 ∧ savedControls args = savedControls v := by
  change Readable m (Value.get 64 v[3] + 152) 8 at weight
  change Readable m (Value.get 64 v[4] + 208) 8 at input
  change Readable m (Value.get 64 v[3] + 88) 8 at output
  change Writable img.code m (Value.get 64 v[4] - 8) 8 at pushRet
  unfold atBlock
  rw [Thread.blockStep_enter lookup, b100_eval]
  simp only [weight, input, output, pushRet, writable_memStore_iff,
    Thread.transfer_call_fn, ↓reduceIte]
  refine ⟨?_, ?step, ?_, ?_⟩
  case step => rfl
  · exact rfl
  · exact by scalar_controls v

/-- Test the residual width after the attention-output matmul returns. -/
theorem matmulReturn {m : KernelData} (v : Regs)
    (scratch : Readable m (word v 4 + 8) 4)
    (status : matmulStatusBad v = false) :
    ∃ w, StepsLe img 30 (atBlock 101 (b101 π) v m) (atBlock 102 (b102 π) w m) ∧
      Keep v w := by
  change Readable m (Value.get 64 v[4] + 8) 4 at scratch
  simp only [matmulStatusBad] at status
  have run : ∃ w, (atBlock 101 (b101 π) v m).blockStep img =
      .next (atBlock 102 (b102 π) w m) ∧ Keep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b101_eval]
    simp only [scratch, status, Bool.false_eq_true, ↓reduceIte,
      Thread.transfer_jump_local, Thread.enter_of_func lookup]
    refine ⟨?_, ?move, ?_⟩
    case move => rfl
    exact by scalar_keep_regs v
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 101).length ≤ 30), rest⟩

/-- A residual width other than one reaches the address separation test. -/
theorem matmulStatusCheck {m : KernelData} (v : Regs)
    (status : matmulStatusOne v ≠ true) :
    ∃ w, StepsLe img 10 (atBlock 102 (b102 π) v m) (atBlock 103 (b103 π) w m) ∧
      Keep v w := by
  simp only [matmulStatusOne] at status
  have run : ∃ w, (atBlock 102 (b102 π) v m).blockStep img =
      .next (atBlock 103 (b103 π) w m) ∧ Keep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b102_eval]
    simp only [status, Bool.false_eq_true, ↓reduceIte,
      Thread.transfer_jump_local, Thread.enter_of_func lookup]
    refine ⟨?_, ?move, ?_⟩
    case move => rfl
    exact by scalar_keep_regs v
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 102).length ≤ 10), rest⟩

/-- Sufficient separation of the source and destination selects the next vectorization test. -/
theorem matmulRowCheck {m : KernelData} (v : Regs)
    (status : matmulRowDone v ≠ true) :
    ∃ w, StepsLe img 12 (atBlock 103 (b103 π) v m) (atBlock 104 (b104 π) w m) ∧
      Keep v w := by
  simp only [matmulRowDone] at status
  have run : ∃ w, (atBlock 103 (b103 π) v m).blockStep img =
      .next (atBlock 104 (b104 π) w m) ∧ Keep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b103_eval]
    simp only [status, Bool.false_eq_true, ↓reduceIte,
      Thread.transfer_jump_local, Thread.enter_of_func lookup]
    refine ⟨?_, ?move, ?_⟩
    case move => rfl
    exact by scalar_keep_regs v
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 103).length ≤ 12), rest⟩

/-- A saved width bound above two selects the vector residual loop. -/
theorem matmulHeadCheck {m : KernelData} (v : Regs)
    (count : Readable m (word v 4 + 192) 4)
    (status : matmulHeadDone m v ≠ true) :
    ∃ w, StepsLe img 14 (atBlock 104 (b104 π) v m) (atBlock 105 (b105 π) w m) ∧
      Keep v w := by
  change Readable m (Value.get 64 v[4] + 192) 4 at count
  simp only [matmulHeadDone] at status
  have run : ∃ w, (atBlock 104 (b104 π) v m).blockStep img =
      .next (atBlock 105 (b105 π) w m) ∧ Keep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b104_eval]
    simp only [count, status, Bool.false_eq_true, ↓reduceIte,
      Thread.transfer_jump_local, Thread.enter_of_func lookup]
    refine ⟨?_, ?move, ?_⟩
    case move => rfl
    exact by scalar_keep_regs v
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 104).length ≤ 14), rest⟩

/-- Set the byte bound and zero the offset for the attention residual. -/
theorem matmulInit {m : KernelData} (v : Regs) :
    ∃ w, StepsLe img 8 (atBlock 105 (b105 π) v m) (atBlock 106 (b106 π) w m) ∧
      Keep v w := by
  have run : ∃ w, (atBlock 105 (b105 π) v m).blockStep img =
      .next (atBlock 106 (b106 π) w m) ∧ Keep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b105_eval,
      Thread.transfer_jump_local, Thread.enter_of_func lookup]
    refine ⟨?_, ?move, ?_⟩
    case move => rfl
    exact by scalar_keep_regs v
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 105).length ≤ 8), rest⟩

/-- Add four floats of the projected attention output to the residual. -/
theorem weightedVector {m : KernelData} (v : Regs) (mx : MxcsrMasked v)
    (output : Readable m (word v 14 + word v 0) 16)
    (input : Readable m (word v 3 + word v 0) 16)
    (destination : Writable img.code m (word v 14 + word v 0) 16) :
    ∃ w n, StepsLe img 18 (atBlock 106 (b106 π) v m)
      (if (!(cmpSpec (word v 0 + 16) (word v 2)).ZF) = true then
        atBlock 106 (b106 π) w n else atBlock 107 (b107 π) w n) ∧
      Keep v w ∧ KeptBytes m n [(word v 14 + word v 0, 16)] := by
  change Readable m (Value.get 64 v[14] + Value.get 64 v[0]) 16 at output
  change Readable m (Value.get 64 v[3] + Value.get 64 v[0]) 16 at input
  change Writable img.code m (Value.get 64 v[14] + Value.get 64 v[0]) 16 at destination
  change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
  let branch : Prop := (!(cmpSpec (Value.get 64 v[0] + 16) (Value.get 64 v[2])).ZF) = true
  have run : ∃ w n, (atBlock 106 (b106 π) v m).blockStep img =
      .next (if branch then atBlock 106 (b106 π) w n else atBlock 107 (b107 π) w n) ∧
      Keep v w ∧ KeptBytes m n [(Value.get 64 v[14] + Value.get 64 v[0], 16)] := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b106_eval]
    extract_lets
    dsimp only [branch]
    simp only [output, input, destination, mx, writable_memStore_iff, ↓reduceIte]
    by_cases h : (!(cmpSpec (Value.get 64 v[0] + 16) (Value.get 64 v[2])).ZF) = true
    · simp only [if_pos h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?_, ?move, ?_, ?_⟩
      case move => rfl
      · exact by scalar_keep_regs v
      · exact KeptBytes.store ..
    · simp only [if_neg h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?_, ?move, ?_, ?_⟩
      case move => rfl
      · exact by scalar_keep_regs v
      · exact KeptBytes.store ..
  obtain ⟨w, n, move, rest, frame⟩ := run
  exact ⟨w, n, StepsLe.blockAt lookup move (by decide : max 1 (counts 106).length ≤ 18), rest, frame⟩

/-- Skip the residual scalar tail when the width is a multiple of four. -/
theorem weightedDispatch {m : KernelData} (v : Regs) :
    ∃ w, StepsLe img 10 (atBlock 107 (b107 π) v m)
      (if (cmpSpec (BitVec.setWidth 32 (Value.get 64 v[12]) &&& 4294967292)
          (BitVec.setWidth 32 (Value.get 64 v[12]))).ZF = true then
        atBlock 179 (b179 π) w m else atBlock 108 (b108 π) w m) ∧ Keep v w := by
  let branch : Prop :=
    (cmpSpec (BitVec.setWidth 32 (Value.get 64 v[12]) &&& 4294967292)
      (BitVec.setWidth 32 (Value.get 64 v[12]))).ZF = true
  have run : ∃ w, (atBlock 107 (b107 π) v m).blockStep img =
      .next (if branch then atBlock 179 (b179 π) w m else atBlock 108 (b108 π) w m) ∧
      Keep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b107_eval]
    dsimp only [branch]
    by_cases h :
        (cmpSpec (BitVec.setWidth 32 (Value.get 64 v[12]) &&& 4294967292)
          (BitVec.setWidth 32 (Value.get 64 v[12]))).ZF = true
    · simp only [if_pos h, Bool.false_eq_true, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact by scalar_keep_regs v
    · simp only [if_neg h, Bool.false_eq_true, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact by scalar_keep_regs v
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 107).length ≤ 10), rest⟩

/-- The remainder count selects the scalar one-cell path or the two-cell vector path. -/
theorem weightedRemainder {m : KernelData} (v : Regs) :
    ∃ w, StepsLe img 9 (atBlock 108 (b108 π) v m)
      (if (cmpSpec (BitVec.setWidth 32 (Value.get 64 v[12]) - BitVec.setWidth 32 (Value.get 64 v[0])) 1).ZF = true then
        atBlock 111 (b111 π) w m else atBlock 109 (b109 π) w m) ∧ Keep v w := by
  let branch : Prop := (cmpSpec (BitVec.setWidth 32 (Value.get 64 v[12]) - BitVec.setWidth 32 (Value.get 64 v[0])) 1).ZF = true
  have run : ∃ w, (atBlock 108 (b108 π) v m).blockStep img =
      .next (if branch then atBlock 111 (b111 π) w m else atBlock 109 (b109 π) w m) ∧
      Keep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b108_eval]
    dsimp only [branch]
    by_cases h : (cmpSpec (BitVec.setWidth 32 (Value.get 64 v[12]) - BitVec.setWidth 32 (Value.get 64 v[0])) 1).ZF = true
    · simp only [if_pos h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact by scalar_keep_regs v
    · simp only [if_neg h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact by scalar_keep_regs v
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 108).length ≤ 9), rest⟩

/-- Add two residual floats and test whether one scalar remains. -/
theorem weightedPair {m : KernelData} (v : Regs) (mx : MxcsrMasked v)
    (output : Readable m (word v 14 + (word v 1 <<< 2)) 8)
    (input : Readable m (word v 3 + (word v 1 <<< 2)) 8)
    (destination : Writable img.code m (word v 14 + (word v 1 <<< 2)) 8) :
    ∃ w n, StepsLe img 16 (atBlock 109 (b109 π) v m)
      (if (testFlags (BitVec.setWidth 8 (Value.get 64 v[2]) &&& 1)).ZF.getD false = true then
        atBlock 112 (b112 π) w n else atBlock 110 (b110 π) w n) ∧
      Keep v w ∧ KeptBytes m n [(word v 14 + (word v 1 <<< 2), 8)] := by
  change Readable m (Value.get 64 v[14] + (Value.get 64 v[1] <<< 2)) 8 at output
  change Readable m (Value.get 64 v[3] + (Value.get 64 v[1] <<< 2)) 8 at input
  change Writable img.code m (Value.get 64 v[14] + (Value.get 64 v[1] <<< 2)) 8 at destination
  change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
  let branch : Prop :=
    (testFlags (BitVec.setWidth 8 (Value.get 64 v[2]) &&& 1)).ZF.getD false = true
  have run : ∃ w n, (atBlock 109 (b109 π) v m).blockStep img =
      .next (if branch then atBlock 112 (b112 π) w n else atBlock 110 (b110 π) w n) ∧
      Keep v w ∧ KeptBytes m n [(Value.get 64 v[14] + (Value.get 64 v[1] <<< 2), 8)] := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b109_eval]
    extract_lets
    dsimp only [branch]
    simp only [output, input, destination, mx, writable_memStore_iff, ↓reduceIte]
    by_cases h :
        (testFlags (BitVec.setWidth 8 (Value.get 64 v[2]) &&& 1)).ZF.getD false = true
    · simp only [if_pos h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?_, ?move, ?_, ?_⟩
      case move => rfl
      · exact by scalar_keep_regs v
      · exact KeptBytes.store ..
    · simp only [if_neg h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?_, ?move, ?_, ?_⟩
      case move => rfl
      · exact by scalar_keep_regs v
      · exact KeptBytes.store ..
  obtain ⟨w, n, move, rest, frame⟩ := run
  exact ⟨w, n, StepsLe.blockAt lookup move (by decide : max 1 (counts 109).length ≤ 16), rest, frame⟩

/-- The pair-tail cursor rounds its offset and enters the scalar accumulation block. -/
theorem weightedPairCursor {m : KernelData} (v : Regs) :
    ∃ w, StepsLe img 7 (atBlock 110 (b110 π) v m) (atBlock 111 (b111 π) w m) ∧
      Keep v w := by
  have run : ∃ w, (atBlock 110 (b110 π) v m).blockStep img =
      .next (atBlock 111 (b111 π) w m) ∧ Keep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b110_eval,
      Thread.transfer_jump_local, Thread.enter_of_func lookup]
    refine ⟨?_, ?move, ?_⟩
    case move => rfl
    exact by scalar_keep_regs v
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 110).length ≤ 7), rest⟩

/-- Add the final residual float using the sign-extended 32-bit index. -/
theorem weightedScalar {m : KernelData} (v : Regs) (mx : MxcsrMasked v)
    (output : Readable m (word v 14 + (cbwSpec 64 (BitVec.setWidth 32 (word v 0))) <<< 2) 4)
    (input : Readable m (word v 3 + (cbwSpec 64 (BitVec.setWidth 32 (word v 0))) <<< 2) 4)
    (destination : Writable img.code m (word v 14 + (cbwSpec 64 (BitVec.setWidth 32 (word v 0))) <<< 2) 4) :
    ∃ w n, StepsLe img 14 (atBlock 111 (b111 π) v m) (atBlock 112 (b112 π) w n) ∧
      Keep v w ∧ KeptBytes m n [(word v 14 + (cbwSpec 64 (BitVec.setWidth 32 (word v 0))) <<< 2, 4)] := by
  change Readable m (Value.get 64 v[14] + (cbwSpec 64 (BitVec.setWidth 32 (Value.get 64 v[0]))) <<< 2) 4 at output
  change Readable m (Value.get 64 v[3] + (cbwSpec 64 (BitVec.setWidth 32 (Value.get 64 v[0]))) <<< 2) 4 at input
  change Writable img.code m (Value.get 64 v[14] + (cbwSpec 64 (BitVec.setWidth 32 (Value.get 64 v[0]))) <<< 2) 4 at destination
  change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
  have run : ∃ w n, (atBlock 111 (b111 π) v m).blockStep img =
      .next (atBlock 112 (b112 π) w n) ∧ Keep v w ∧
      KeptBytes m n [(Value.get 64 v[14] + (cbwSpec 64 (BitVec.setWidth 32 (Value.get 64 v[0]))) <<< 2, 4)] := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b111_eval]
    extract_lets
    simp only [output, input, destination, mx, ↓reduceIte,
      Thread.transfer_jump_local, Thread.enter_of_func lookup]
    refine ⟨?_, ?_, ?move, ?_, ?_⟩
    case move => rfl
    · exact by scalar_keep_regs v
    · exact KeptBytes.store ..
  obtain ⟨w, n, move, rest, frame⟩ := run
  exact ⟨w, n, StepsLe.blockAt lookup move (by decide : max 1 (counts 111).length ≤ 14), rest, frame⟩

/-- Load the FFN RMSnorm weights and output pointer and select the sum-of-squares path. -/
theorem weightedMetadata {m : KernelData} (v : Regs)
    (base : Readable m (word v 4 + 56) 8)
    (cache : Readable m (memLoad m (word v 4 + 56) 64 + 56) 8)
    (weights : Readable m (memLoad m (word v 4 + 56) 64 + 144) 8)
    (count : Readable m (word v 4 + 192) 4) :
    ∃ w, StepsLe img 12 (atBlock 112 (b112 π) v m)
      (if ((cmpSpec (memLoad m (Value.get 64 v[4] + 192) 32) (2 : BitVec 32)).CF ||
          (cmpSpec (memLoad m (Value.get 64 v[4] + 192) 32) (2 : BitVec 32)).ZF) = true then
        atBlock 212 (b212 π) w m else atBlock 113 (b113 π) w m) ∧ FrameKeep v w := by
  change Readable m (Value.get 64 v[4] + 56) 8 at base
  change Readable m (memLoad m (Value.get 64 v[4] + 56) 64 + 56) 8 at cache
  change Readable m (memLoad m (Value.get 64 v[4] + 56) 64 + 144) 8 at weights
  change Readable m (Value.get 64 v[4] + 192) 4 at count
  let branch : Prop :=
    ((cmpSpec (memLoad m (Value.get 64 v[4] + 192) 32) (2 : BitVec 32)).CF ||
      (cmpSpec (memLoad m (Value.get 64 v[4] + 192) 32) (2 : BitVec 32)).ZF) = true
  have run : ∃ w, (atBlock 112 (b112 π) v m).blockStep img =
      .next (if branch then atBlock 212 (b212 π) w m else atBlock 113 (b113 π) w m) ∧ FrameKeep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b112_eval]
    dsimp only [branch]
    simp only [base, cache, weights, count, ↓reduceIte]
    by_cases h :
        ((cmpSpec (memLoad m (Value.get 64 v[4] + 192) 32) (2 : BitVec 32)).CF ||
          (cmpSpec (memLoad m (Value.get 64 v[4] + 192) 32) (2 : BitVec 32)).ZF) = true
    · simp only [if_pos h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact ⟨rfl, rfl, by scalar_controls v⟩
    · simp only [if_neg h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact ⟨rfl, rfl, by scalar_controls v⟩
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 112).length ≤ 12), rest⟩

/-- Initialize the FFN RMSnorm sum-of-squares cursor and accumulator. -/
theorem projectionSetup {m : KernelData} (v : Regs) :
    ∃ w, StepsLe img 9 (atBlock 113 (b113 π) v m) (atBlock 114 (b114 π) w m) ∧
      FrameKeep v w := by
  have run : ∃ w, (atBlock 113 (b113 π) v m).blockStep img =
      .next (atBlock 114 (b114 π) w m) ∧ FrameKeep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b113_eval,
      Thread.transfer_jump_local, Thread.enter_of_func lookup]
    refine ⟨?_, ?move, ?_⟩
    case move => rfl
    exact ⟨rfl, rfl, by scalar_controls v⟩
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 113).length ≤ 9), rest⟩

/-- Square four FFN RMSnorm inputs and accumulate the four lanes. -/
theorem projectionVector {m : KernelData} (v : Regs) (mx : MxcsrMasked v)
    (source : Readable m (word v 0) 16) :
    ∃ w, StepsLe img 25 (atBlock 114 (b114 π) v m)
      (if (!(cmpSpec (word v 0 + 16) (word v 2)).ZF) = true then
        atBlock 114 (b114 π) w m else atBlock 115 (b115 π) w m) ∧ FrameKeep v w := by
  change Readable m (Value.get 64 v[0]) 16 at source
  change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
  let branch : Prop := (!(cmpSpec (Value.get 64 v[0] + 16) (Value.get 64 v[2])).ZF) = true
  have run : ∃ w, (atBlock 114 (b114 π) v m).blockStep img =
      .next (if branch then atBlock 114 (b114 π) w m else atBlock 115 (b115 π) w m) ∧ FrameKeep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b114_eval]
    extract_lets
    dsimp only [branch]
    simp only [source, mx, ↓reduceIte]
    by_cases h : (!(cmpSpec (Value.get 64 v[0] + 16) (Value.get 64 v[2])).ZF) = true
    · simp only [if_pos h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact ⟨rfl, rfl, by scalar_controls v⟩
    · simp only [if_neg h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact ⟨rfl, rfl, by scalar_controls v⟩
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 114).length ≤ 25), rest⟩

/-- Test for leftover FFN RMSnorm inputs after the four-float scan. -/
theorem projectionTailDispatch {m : KernelData} (v : Regs) :
    ∃ w, StepsLe img 8 (atBlock 115 (b115 π) v m)
      (if (testFlags (BitVec.setWidth 8 (Value.get 64 v[12]) &&& 3)).ZF.getD false = true then
        atBlock 173 (b173 π) w m else atBlock 116 (b116 π) w m) ∧ FrameKeep v w := by
  let branch : Prop :=
    (testFlags (BitVec.setWidth 8 (Value.get 64 v[12]) &&& 3)).ZF.getD false = true
  have run : ∃ w, (atBlock 115 (b115 π) v m).blockStep img =
      .next (if branch then atBlock 173 (b173 π) w m else atBlock 116 (b116 π) w m) ∧ FrameKeep v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b115_eval]
    dsimp only [branch]
    by_cases h : (testFlags (BitVec.setWidth 8 (Value.get 64 v[12]) &&& 3)).ZF.getD false = true
    · simp only [if_pos h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact ⟨rfl, rfl, by scalar_controls v⟩
    · simp only [if_neg h, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?move, ?_⟩
      case move => rfl
      exact ⟨rfl, rfl, by scalar_controls v⟩
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, StepsLe.blockAt lookup move (by decide : max 1 (counts 115).length ≤ 8), rest⟩

/-- The output counter increment enters the next attention row when the row remains active. -/
theorem outputCounterNext {m : KernelData} (v : Regs)
    (metadata : Readable m (word v 4 + 120) 8)
    (counter : Writable img.code m (word v 4 + 72) 4)
    (counterRead : Readable
      (memStore m (word v 4 + 72) (memLoad m (word v 4 + 72) 32 + 1))
      (word v 4 + 72) 4)
    (row : Readable
      (memStore m (word v 4 + 72) (memLoad m (word v 4 + 72) 32 + 1))
      (word v 4 + 56) 8)
    (value : Readable
      (memStore m (word v 4 + 72) (memLoad m (word v 4 + 72) 32 + 1))
      (memLoad (memStore m (word v 4 + 72) (memLoad m (word v 4 + 72) 32 + 1))
        (word v 4 + 56) 64 + 12) 4)
    (branch : outputCounterBranch m v = true) :
    ∃ w n, StepsLe img 25 (atBlock 97 (b97 π) v m) (atBlock 46 (b46 π) w n) ∧
      PostKeep v w ∧ KeptBytes m n [(word v 4 + 72, 4)] := by
  change Readable m (Value.get 64 v[4] + 120) 8 at metadata
  change Writable img.code m (Value.get 64 v[4] + 72) 4 at counter
  change Readable
    (memStore m (Value.get 64 v[4] + 72) (memLoad m (Value.get 64 v[4] + 72) 32 + 1))
    (Value.get 64 v[4] + 72) 4 at counterRead
  change Readable
    (memStore m (Value.get 64 v[4] + 72) (memLoad m (Value.get 64 v[4] + 72) 32 + 1))
    (Value.get 64 v[4] + 56) 8 at row
  change Readable
    (memStore m (Value.get 64 v[4] + 72) (memLoad m (Value.get 64 v[4] + 72) 32 + 1))
    (memLoad (memStore m (Value.get 64 v[4] + 72) (memLoad m (Value.get 64 v[4] + 72) 32 + 1))
      (Value.get 64 v[4] + 56) 64 + 12) 4 at value
  simp only [outputCounterBranch] at branch
  let m₁ := memStore m (Value.get 64 v[4] + 72) (memLoad m (Value.get 64 v[4] + 72) 32 + 1)
  have run : ∃ w, (atBlock 97 (b97 π) v m).blockStep img =
      .next (atBlock 46 (b46 π) w m₁) ∧
      PostKeep v w ∧ KeptBytes m m₁ [(Value.get 64 v[4] + 72, 4)] := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b97_eval]
    dsimp only [m₁, outputCounterBranch]
    simp only [metadata, counter, counterRead, row, value, branch,
      writable_memStore_iff, ↓reduceIte, Thread.transfer_jump_local,
      Thread.enter_of_blocks lookup (b := 46) (body := b46 π) rfl,
      Option.map_some, Thread.Outcome.ofOption_some]
    refine ⟨?_, ?move, ?_⟩
    case move => rfl
    constructor
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by scalar_controls v⟩
    · exact KeptBytes.store ..
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, m₁, StepsLe.blockAt lookup move (by decide : max 1 (counts 97).length ≤ 25), rest⟩

/-- The final attention head advances to the output projection. -/
theorem outputCounterFinish {m : KernelData} (v : Regs)
    (metadata : Readable m (word v 4 + 120) 8)
    (counter : Writable img.code m (word v 4 + 72) 4)
    (counterRead : Readable
      (memStore m (word v 4 + 72) (memLoad m (word v 4 + 72) 32 + 1))
      (word v 4 + 72) 4)
    (row : Readable
      (memStore m (word v 4 + 72) (memLoad m (word v 4 + 72) 32 + 1))
      (word v 4 + 56) 8)
    (value : Readable
      (memStore m (word v 4 + 72) (memLoad m (word v 4 + 72) 32 + 1))
      (memLoad (memStore m (word v 4 + 72) (memLoad m (word v 4 + 72) 32 + 1))
        (word v 4 + 56) 64 + 12) 4)
    (branch : outputCounterBranch m v ≠ true) :
    ∃ w n, StepsLe img 25 (atBlock 97 (b97 π) v m) (atBlock 98 (b98 π) w n) ∧
      PostKeep v w ∧ KeptBytes m n [(word v 4 + 72, 4)] := by
  change Readable m (Value.get 64 v[4] + 120) 8 at metadata
  change Writable img.code m (Value.get 64 v[4] + 72) 4 at counter
  change Readable
    (memStore m (Value.get 64 v[4] + 72) (memLoad m (Value.get 64 v[4] + 72) 32 + 1))
    (Value.get 64 v[4] + 72) 4 at counterRead
  change Readable
    (memStore m (Value.get 64 v[4] + 72) (memLoad m (Value.get 64 v[4] + 72) 32 + 1))
    (Value.get 64 v[4] + 56) 8 at row
  change Readable
    (memStore m (Value.get 64 v[4] + 72) (memLoad m (Value.get 64 v[4] + 72) 32 + 1))
    (memLoad (memStore m (Value.get 64 v[4] + 72) (memLoad m (Value.get 64 v[4] + 72) 32 + 1))
      (Value.get 64 v[4] + 56) 64 + 12) 4 at value
  simp only [outputCounterBranch] at branch
  let m₁ := memStore m (Value.get 64 v[4] + 72) (memLoad m (Value.get 64 v[4] + 72) 32 + 1)
  have run : ∃ w, (atBlock 97 (b97 π) v m).blockStep img =
      .next (atBlock 98 (b98 π) w m₁) ∧
      PostKeep v w ∧ KeptBytes m m₁ [(Value.get 64 v[4] + 72, 4)] := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b97_eval]
    dsimp only [m₁, outputCounterBranch]
    simp only [metadata, counter, counterRead, row, value, branch,
      if_neg branch, Bool.false_eq_true, writable_memStore_iff, ↓reduceIte,
      Thread.transfer_jump_local,
      Thread.enter_of_blocks lookup (b := 98) (body := b98 π) rfl,
      Option.map_some, Thread.Outcome.ofOption_some]
    refine ⟨?_, ?move, ?_⟩
    case move => rfl
    constructor
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by scalar_controls v⟩
    · exact KeptBytes.store ..
  obtain ⟨w, move, rest⟩ := run
  exact ⟨w, m₁, StepsLe.blockAt lookup move (by decide : max 1 (counts 97).length ≤ 25), rest⟩

end ProvableZdr.Llama2c.Compute.Forward.Softmax
