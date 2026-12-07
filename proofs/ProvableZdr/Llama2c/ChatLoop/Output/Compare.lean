import ProvableZdr.Llama2c.ChatLoop.Assistant.Next
import ProvableZdr.Llama2c.ChatLoop.Decode.Lookup

namespace ProvableZdr.Llama2c.ChatLoop.Output
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.chat
open ForwardSite (lookup)
open Compute.Greedy (Site)
open Assistant (index length)
set_option maxRecDepth 16000

def pending (v : Regs) := decide ((index v).toNat<(length v).toNat)
def eos (s : Site) (v : Regs) := ((s.index v).setWidth 32 == (2 : BitVec 32))
def testLabel : Site → Bool → Nat | .initial,true => 54 | .initial,false => 20 | .subsequent,true => 50 | .subsequent,false => 43
noncomputable def testBody : Site → Bool → Placement → Body KernelData
  | .initial,true => b54 | .initial,false => b20 | .subsequent,true => b50 | .subsequent,false => b43
noncomputable def test (s : Site) (more : Bool) (v : Regs) (m : KernelData) (st : List (Frame KernelData)) : Thread KernelData :=
  ⟨"chat",testLabel s more,0,⟨v,testBody s more Img.place_chat,m⟩,st⟩

private theorem countTest (v : Regs) (i : (index v).toNat<2^31) (n : (length v).toNat<2^31) :
    let a := cmpSpec (index v) (length v)
    let b := cmpSpec (length v) (index v)
    (a.SF != a.OF)=pending v ∧ (!(b.ZF || (b.SF != b.OF)))=pending v := by
  have sign (x : BitVec 32) (fits : x.toNat<2^31) : x.toInt=x.toNat :=
    BitVec.toInt_eq_toNat_of_msb (BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega))
  dsimp only
  rw [X86Proofs.Refine.cmpSpec_lt,cmpSpec_ZF,X86Proofs.Refine.cmpSpec_lt,X86Proofs.Refine.beq_or_toInt_lt,
    sign _ i,sign _ n]
  simp only [pending,Int.ofNat_lt,Int.ofNat_le]
  refine ⟨trivial,?_⟩
  by_cases h : (index v).toNat<(length v).toNat
  · simp [h,Nat.not_le.mpr h]
  · simp [h,Nat.le_of_not_gt h]

/-- Both greedy scans first compare the post-increment user index and the
    encoded count. The first site uses JL, the subsequent site uses JG with
    the operands reversed. A pending token suppresses decode. -/
theorem tested (s : Site) (v : Regs) (m : KernelData) (st : List (Frame KernelData))
    (i : (index v).toNat<2^31) (n : (length v).toNat<2^31) :
    ∃ w, StepsLe Img.image 2 ((s.atPhase .finish Img.place_chat v m).withStack st) (test s (pending v) w m st) ∧
      Keep v w ∧ w[1]=v[1] ∧ w[22]=v[22] := by
  obtain ⟨first,second⟩ := countTest v i n
  unfold index length word at first second
  have run : ∃ w, ((s.atPhase .finish Img.place_chat v m).withStack st).blockStep Img.image=.next (test s (pending v) w m st) ∧
      Keep v w ∧ w[1]=v[1] ∧ w[22]=v[22] := by
    cases s <;> simp only [Site.atPhase,Site.label,Site.body,Thread.withStack,Thread.blockStep_enter lookup]
    all_goals first | rw [b19_eval,first] | rw [b42_eval,second]
    all_goals cases more : pending v <;> simp only [Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    all_goals exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
  obtain ⟨w,step,rest⟩ := run
  exact ⟨w,StepsLe.blockAt lookup step (by change max 1 (counts (s.label .finish)).length≤2; cases s <;> decide),rest⟩

end ProvableZdr.Llama2c.ChatLoop.Output
