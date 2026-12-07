import ProvableZdr.Llama2c.ChatLoop.Assistant.Select

namespace ProvableZdr.Llama2c.ChatLoop.Assistant
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.chat
open ForwardSite (lookup)
set_option maxRecDepth 16000

noncomputable def choose (v : Regs) (m : KernelData) (st : List (Frame KernelData)) : Thread KernelData :=
  ⟨"chat",34,0,⟨v,b34 Img.place_chat,m⟩,st⟩
noncomputable def takePrompt (v : Regs) (m : KernelData) (st : List (Frame KernelData)) : Thread KernelData :=
  ⟨"chat",35,0,⟨v,b35 Img.place_chat,m⟩,st⟩
def index (v : Regs) := (word v 3).setWidth 32
def length (v : Regs) := (word v 12).setWidth 32

/-- The repeated assistant printf reloads encode's returned count. The loop
    reaches the same signed comparison directly on later positions. -/
theorem reload (v : Regs) (m : KernelData) (st : List (Frame KernelData)) (access : Readable m (word v 4+92) 4) :
    ∃ w, StepsLe Img.image 1 (count true v m st) (choose w m st) ∧ LoopKept v w ∧
      w[5]=v[5] ∧ w[15]=v[15] ∧ w[3]=v[3] ∧ length w=memLoad m (word v 4+92) 32 := by
  have run : ∃ w, (count true v m st).blockStep Img.image=.next (choose w m st) ∧ LoopKept v w ∧
      w[5]=v[5] ∧ w[15]=v[15] ∧ w[3]=v[3] ∧ length w=memLoad m (word v 4+92) 32 := by
    change Readable m (v[4].get 64+92) 4 at access
    simp only [count,countLabel,↓reduceIte,Thread.blockStep_enter lookup,b33_eval,ite_eq_left access,
      Thread.transfer_jump_local,Thread.enter_of_func lookup]
    exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,by simp [length,word,Value.get]⟩
  obtain ⟨w,step,rest⟩ := run
  exact ⟨w,StepsLe.blockAt lookup step (by decide),rest⟩

private theorem branch (v : Regs) (m : KernelData) (st : List (Frame KernelData)) {i n : Nat}
    (idx : index v=BitVec.ofNat 32 i) (num : length v=BitVec.ofNat 32 n) (iFit : i<2^31) (nFit : n<2^31) :
    ∃ w, StepsLe Img.image 2 (choose v m st)
      (if i<n then takePrompt w m st else (ForwardSite.block .subsequent w m).withStack st) ∧
      LoopKept v w ∧ w[5]=v[5] ∧ w[12]=v[12] ∧ w[3]=v[3] ∧ w[15]=v[15] := by
  have cmp := compareCounters i n iFit nFit
  unfold index word at idx; unfold length word at num
  have test : ∃ w, (choose v m st).blockStep Img.image=.next
      (if i<n then takePrompt w m st else (ForwardSite.block .subsequent w m).withStack st) ∧
      LoopKept v w ∧ w[5]=v[5] ∧ w[12]=v[12] ∧ w[3]=v[3] ∧ w[15]=v[15] := by
    simp only [choose,Thread.blockStep_enter lookup,b34_eval,idx,num,cmp]
    by_cases h : i<n
    · simp only [h,show ¬n≤i by omega,decide_false,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
      exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
    · simp only [h,show n≤i by omega,decide_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
      exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
  obtain ⟨w,step,keep⟩ := test
  exact ⟨w,StepsLe.blockAt lookup step (by decide),keep⟩

def array (v : Regs) (m : KernelData) := memLoad m (word v 4+8) 64

private theorem forced (v : Regs) (m : KernelData) (st : List (Frame KernelData)) {i : Nat}
    (idx : index v=BitVec.ofNat 32 i) (small : i<2^31) (slot : Readable m (word v 4+8) 8)
    (src : Readable m (cell (array v m) i) 4) :
    ∃ w, StepsLe Img.image 4 (takePrompt v m st) ((ForwardSite.block .subsequent w m).withStack st) ∧
      LoopKept v w ∧ w[5]=v[5] ∧ w[12]=v[12] ∧ index w=BitVec.ofNat 32 (i+1) ∧
      ForwardSite.token .subsequent w=memLoad m (cell (array v m) i) 32 := by
  have scaled : (index v).signExtend 64 <<< 2=BitVec.ofNat 64 (4*i) := by
    rw [idx,Compute.Matmul.signExtendIndex small,Compute.Matmul.scalarOffset]
  unfold index word at scaled idx
  change Readable m (v[4].get 64+8) 8 at slot
  unfold cell array word at src
  have exec : ∃ w, (takePrompt v m st).blockStep Img.image=.next ((ForwardSite.block .subsequent w m).withStack st) ∧
      LoopKept v w ∧ w[5]=v[5] ∧ w[12]=v[12] ∧ index w=BitVec.ofNat 32 (i+1) ∧
      ForwardSite.token .subsequent w=memLoad m (cell (array v m) i) 32 := by
    simp only [takePrompt,Thread.blockStep_enter lookup,b35_eval,ite_eq_left slot,scaled,ite_eq_left src,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,?_,?_⟩
    · change (((v[3].get 64).setWidth 32+1).setWidth 64).setWidth 32=_
      rw [idx,BitVec.ofNat_add]; simp
    · simp [ForwardSite.token,cell,array,word,Value.get]
  obtain ⟨w,step,rest⟩ := exec
  exact ⟨w,StepsLe.blockAt lookup step (by decide),rest⟩

/-- Every subsequent position selects the next forced prompt token if one
    remains, or retains the previous greedy sample. Both reach the same forward
    CALL with an in-vocabulary token and the original position register. -/
theorem nextToken (v : Regs) (m : KernelData) (st : List (Frame KernelData)) {i n : Nat}
    (idx : index v=BitVec.ofNat 32 i) (num : length v=BitVec.ofNat 32 n) (iFit : i<2^31)
    (slot : Readable m (word v 4+8) 8) (tokens : Tokens m (array v m) n)
    (sample : n≤i → (ForwardSite.token .subsequent v).toNat<32000) :
    ∃ w, StepsLe Img.image 6 (choose v m st) ((ForwardSite.block .subsequent w m).withStack st) ∧
      LoopKept v w ∧ w[5]=v[5] ∧ w[12]=v[12] ∧ index w=BitVec.ofNat 32 (if i<n then i+1 else i) ∧
      ForwardSite.token .subsequent w=(if i<n then memLoad m (cell (array v m) i) 32 else ForwardSite.token .subsequent v) ∧
      (ForwardSite.token .subsequent w).toNat<32000 := by
  obtain ⟨u,leading,kept,pos,len,bx,last⟩ := branch v m st idx num iFit tokens.length
  have ui : index u=BitVec.ofNat 32 i := by unfold index word at idx ⊢; rw [bx]; exact idx
  have us : word u 4=word v 4 := congrArg (Value.get 64) kept.stack
  have arr : array u m=array v m := by unfold array; rw [us]
  by_cases h : i<n
  · rw [ite_eq_left h] at leading
    obtain ⟨w,tail,bank,pos',len',idx',token⟩ := forced u m st ui iFit (us ▸ slot) (arr ▸ tokens.read i h)
    rw [arr] at token
    exact ⟨w,leading.trans tail,kept.trans bank,pos'.trans pos,len'.trans len,by simpa [h] using idx',
      by simpa [h] using token,token ▸ tokens.vocab i h⟩
  · rw [ite_eq_right h] at leading
    have eq : ForwardSite.token .subsequent u=ForwardSite.token .subsequent v := by simp only [ForwardSite.token,word,last]
    exact ⟨u,leading.mono (by decide),kept,pos,len,by simpa [h] using ui,by simpa [h] using eq,eq ▸ sample (by omega)⟩

end ProvableZdr.Llama2c.ChatLoop.Assistant
