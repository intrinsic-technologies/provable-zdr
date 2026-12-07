import ProvableZdr.Llama2c.ChatLoop.ForwardSite
import ProvableZdr.Llama2c.ChatLoop.Assistant.Print
import ProvableZdr.Llama2c.Compute.Matmul.Arithmetic

namespace ProvableZdr.Llama2c.ChatLoop.Assistant
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.chat
open ForwardSite (lookup)
set_option maxRecDepth 16000

def cell (tokens : BitVec 64) (i : Nat) := tokens+BitVec.ofNat 64 (4*i)
structure Tokens (m : KernelData) (p : BitVec 64) (n : Nat) : Prop where
  length : n<2^31
  read : ∀ i<n, Readable m (cell p i) 4
  vocab : ∀ i<n, (memLoad m (cell p i) 32).toNat<32000

structure LoopKept (v w : Regs) : Prop where
  stack : w[4]=v[4]
  sampler : w[13]=v[13]
  r14 : w[14]=v[14]
  controls : savedControls w=savedControls v
  df : w[22]=v[22]

theorem LoopKept.trans {v w u} (a : LoopKept v w) (b : LoopKept w u) : LoopKept v u :=
  ⟨b.stack.trans a.stack,b.sampler.trans a.sampler,b.r14.trans a.r14,b.controls.trans a.controls,b.df.trans a.df⟩

private theorem counter {i : Nat} (small : i<2^31) : (BitVec.ofNat 32 i).toInt=i := by
  have nat : (BitVec.ofNat 32 i).toNat=i := by rw [BitVec.toNat_ofNat]; omega
  have sign := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by rw [nat]; omega)
  rw [BitVec.toInt_eq_toNat_of_msb sign,nat]

theorem compareCounters (i n : Nat) (idx : i<2^31) (len : n<2^31) :
    let f := cmpSpec (BitVec.ofNat 32 i) (BitVec.ofNat 32 n)
    (f.SF==f.OF)=decide (n≤i) := by
  dsimp only
  rw [X86Proofs.Refine.cmpSpec_ge,counter idx,counter len,Bool.eq_iff_iff]
  simp

private theorem positiveCount {n : Nat} (positive : 0<n) (small : n<2^31) :
    let x := BitVec.ofNat 32 n
    let f := testFlags (x &&& x)
    (f.ZF.getD false || (f.SF.getD false != f.OF.getD false))=false := by
  dsimp only; rw [BitVec.and_self]
  have nat : (BitVec.ofNat 32 n).toNat=n := by rw [BitVec.toNat_ofNat]; omega
  have sign := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by rw [nat]; omega)
  have ne : BitVec.ofNat 32 n≠0 := by intro z; rw [z] at nat; change 0=n at nat; omega
  change (((BitVec.ofNat 32 n)==0) || ((BitVec.ofNat 32 n).msb != false))=false
  simp [sign]; exact ne

noncomputable def firstLoad (v : Regs) (m : KernelData) (st : List (Frame KernelData)) : Thread KernelData :=
  ⟨"chat",12,0,⟨v,b12 Img.place_chat,m⟩,st⟩

/-- On the first encode success a positive count forces token zero from the
    array. The first forward call receives that vocabulary ID at position zero. -/
theorem firstToken (v : Regs) (m : KernelData) (st : List (Frame KernelData)) {n : Nat}
    (countRead : Readable m (word v 4+92) 4) (size : memLoad m (word v 4+92) 32=BitVec.ofNat 32 n)
    (tokens : Tokens m (word v 14) n) (nonempty : 0<n) :
    ∃ w, StepsLe Img.image 5 (count false v m st) ((ForwardSite.block .initial w m).withStack st) ∧
      LoopKept v w ∧ w[15]=v[15] ∧ word w 3=1 ∧ (word w 12).setWidth 32=BitVec.ofNat 32 n ∧
      ForwardSite.token .initial w=memLoad m (word v 14) 32 ∧ (ForwardSite.token .initial w).toNat<32000 := by
  have flag := positiveCount nonempty tokens.length
  have enter : ∃ u, (count false v m st).blockStep Img.image=.next (firstLoad u m st) ∧
      LoopKept v u ∧ u[15]=v[15] ∧ (word u 12).setWidth 32=BitVec.ofNat 32 n := by
    simp only [count,countLabel,Bool.false_eq_true,↓reduceIte,Thread.blockStep_enter lookup,b11_eval]
    change Readable m (v[4].get 64+92) 4 at countRead
    change memLoad m (v[4].get 64+92) 32=_ at size
    rw [ite_eq_left countRead,size,ite_eq_right (by simpa only [flag] using Bool.false_ne_true),
      Thread.transfer_jump_local,Thread.enter_of_func lookup]
    exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,by simp [word,Value.get]⟩
  obtain ⟨u,start,kept,r15,num⟩ := enter
  have addr : word u 14=word v 14 := congrArg (Value.get 64) kept.r14
  have read : Readable m (u[14].get 64) 4 := by
    change Readable m (word u 14) 4; rw [addr]; simpa [cell] using tokens.read 0 nonempty
  have load : ∃ w, (firstLoad u m st).blockStep Img.image=.next ((ForwardSite.block .initial w m).withStack st) ∧
      LoopKept u w ∧ w[15]=u[15] ∧ word w 3=1 ∧ w[12]=u[12] ∧
      ForwardSite.token .initial w=memLoad m (word u 14) 32 := by
    simp only [firstLoad,Thread.blockStep_enter lookup,b12_eval,ite_eq_left read,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,by simp [ForwardSite.token,word,Value.get]⟩
  obtain ⟨w,step,bank,last,bx,num',token⟩ := load
  rw [addr] at token
  refine ⟨w,(StepsLe.blockAt lookup start (n:=3) (by decide)).trans (StepsLe.blockAt lookup step (n:=2) (by decide)),
    kept.trans bank,last.trans r15,bx,?_,token,?_⟩
  · unfold word at num ⊢; rw [num']; exact num
  · rw [token]; simpa [cell] using tokens.vocab 0 nonempty

end ProvableZdr.Llama2c.ChatLoop.Assistant
