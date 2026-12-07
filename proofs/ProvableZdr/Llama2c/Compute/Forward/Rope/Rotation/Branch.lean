import ProvableZdr.Llama2c.Compute.Forward.Rope.Rotation.Calls
import ProvableZdr.Llama2c.Img.Evals57
import ProvableZdr.Llama2c.Img.Evals58

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Rotation
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
set_option maxRecDepth 18000

/-- The signed JG test used for both the key dimension and the loop backedge. -/
def lessThanDim (i : Nat) : Bool :=
  let f := cmpSpec (4096 : BitVec 32) (BitVec.ofNat 32 (2*i))
  !(f.ZF || (f.SF != f.OF))

private theorem checks : (List.range 2049).all (fun i => lessThanDim i == decide (i < 2048)) = true := by decide +kernel

theorem testDim {i : Nat} (h : i ≤ 2048) : lessThanDim i = decide (i < 2048) :=
  beq_iff_eq.mp (List.all_eq_true.mp checks i (List.mem_range.mpr (by omega)))

/-- Under the 7B configuration, every active pair executes the path updating both Q and K. -/
theorem both (v : Regs) (m : KernelData) {i : Nat} (hi : i < 2048)
    (ix : (Value.get 64 v[13]).setWidth 32 = BitVec.ofNat 32 (2*i))
    (cos : Readable m (Value.get 64 v[4]+296) 4) (sin : Readable m (Value.get 64 v[4]+300) 4)
    (dim : Readable m (Value.get 64 v[4]+136) 4) (len : memLoad m (Value.get 64 v[4]+136) 32 = 4096) :
    ∃ w, StepsLe Img.image 4 (block 35 (b35 Img.place_forward) v m) (block 37 (b37 Img.place_forward) w m) ∧ Keep v w := by
  have take : lessThanDim i = true := (testDim (by omega)).trans (decide_eq_true hi)
  obtain ⟨w,move,keep⟩ : ∃ w, (block 35 (b35 Img.place_forward) v m).blockStep Img.image =
      .next (block 37 (b37 Img.place_forward) w m) ∧ Keep v w := by
    unfold block
    rw [Thread.blockStep_enter Pair.lookup,b35_eval]
    simp only [cos,sin,dim,len,ix,↓reduceIte]
    unfold lessThanDim at take
    simp only [take,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func Pair.lookup]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨w,StepsLe.blockAt Pair.lookup move (by decide : max 1 (counts 35).length ≤ 4),keep⟩

/-- The register relations for the edge that increments R13 by two and preserves
the other loop variables. -/
structure Advance (v w : Regs) : Prop where
  bx : w[3] = v[3]
  sp : w[4] = v[4]
  bp : w[5] = v[5]
  dim : w[12] = v[12]
  pair : word w 13 = word v 13 + 2
  query : w[14] = v[14]
  cos : w[15] = v[15]
  control : savedControls w = savedControls v

theorem nextPair (v : Regs) (m : KernelData) {i : Nat} (h : i < 2048)
    (idx : Value.get 64 v[13] = BitVec.ofNat 64 (2*i)) (dim : (Value.get 64 v[12]).setWidth 32 = 4096) :
    ∃ w, StepsLe Img.image 3 (block 39 (b39 Img.place_forward) v m)
      (if i+1 < 2048 then block 33 (b33 Img.place_forward) w m else block 40 (b40 Img.place_forward) w m) ∧ Advance v w := by
  have add : ((BitVec.ofNat 64 (2*i)) + 2).setWidth 32 = BitVec.ofNat 32 (2*(i+1)) := by
    rw [show 2*(i+1) = 2*i+2 by omega,BitVec.ofNat_add]
    bv_omega
  have branch := testDim (by omega : i+1 ≤ 2048)
  unfold lessThanDim at branch
  obtain ⟨w,move,regs⟩ : ∃ w, (block 39 (b39 Img.place_forward) v m).blockStep Img.image =
      .next (if i+1 < 2048 then block 33 (b33 Img.place_forward) w m else block 40 (b40 Img.place_forward) w m) ∧ Advance v w := by
    unfold block
    rw [Thread.blockStep_enter Pair.lookup,b39_eval]
    simp only [idx,dim,add,branch,decide_eq_true_eq]
    by_cases last : i+1 < 2048
    · simp only [last,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func Pair.lookup]
      refine ⟨?_,?again,?_⟩
      case again => rfl
      exact ⟨rfl,rfl,rfl,rfl,congrArg (· + 2) idx.symm,rfl,rfl,rfl⟩
    · simp only [last,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func Pair.lookup]
      refine ⟨?_,?done,?_⟩
      case done => rfl
      exact ⟨rfl,rfl,rfl,rfl,congrArg (· + 2) idx.symm,rfl,rfl,rfl⟩
  exact ⟨w,StepsLe.blockAt Pair.lookup move (by decide : max 1 (counts 39).length ≤ 3),regs⟩

end ProvableZdr.Llama2c.Compute.Forward.Rope.Rotation
