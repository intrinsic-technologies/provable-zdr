import ProvableZdr.Llama2c.ChatLoop.Assistant.Next
import ProvableZdr.Llama2c.ChatLoop.InputWindow

namespace ProvableZdr.Llama2c.ChatLoop.Assistant
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Compute.Greedy (Site)

def computeSite (again : Bool) : Site := if again then .subsequent else .initial

/-- The encode normal arm has at least BOS and one text token. At either
    freshly printed prompt the machine consumes the first token, advances the
    index to one, and still has a forced token pending for the PTY budget. -/
structure Fresh (again : Bool) (v w : Regs) (m : KernelData) (p : BitVec 64) (n : Nat) : Prop where
  kept : LoopKept v w
  idx : index w=1
  count : length w=BitVec.ofNat 32 n
  pending : (index w).toNat<n
  token : ForwardSite.token (computeSite again) w=memLoad m p 32
  vocabulary : (ForwardSite.token (computeSite again) w).toNat<32000
  position : ForwardSite.position (computeSite again) w=(if again then (word v 5).setWidth 32 else 0)

theorem fresh (again : Bool) (v : Regs) (m : KernelData) (st : List (Frame KernelData)) {p n}
    (tokens : Tokens m p n) (two : 2≤n) (size : memLoad m (word v 4+92) 32=BitVec.ofNat 32 n)
    (countRead : Readable m (word v 4+92) 4) (first : again=false → word v 14=p)
    (later : again=true → index v=0 ∧ Readable m (word v 4+8) 8 ∧ array v m=p) :
    ∃ w, StepsLe Img.image 7 (count again v m st) ((ForwardSite.block (computeSite again) w m).withStack st) ∧
      Fresh again v w m p n := by
  cases again with
  | false =>
    obtain ⟨w,run,keep,_,bx,num,token,valid⟩ := firstToken v m st countRead size (first rfl ▸ tokens) (by omega)
    have idx : index w=1 := by unfold index; rw [bx]; rfl
    exact ⟨w,run.mono (by decide),keep,idx,num,idx ▸ (by change 1<n; omega),token.trans (congrArg (fun a => memLoad m a 32) (first rfl)),valid,rfl⟩
  | true =>
    obtain ⟨zero,slot,ptr⟩ := later rfl
    obtain ⟨u,lead,keep,pos,last,bx,num⟩ := reload v m st countRead
    have z : index u=BitVec.ofNat 32 0 := by unfold index word at zero ⊢; rw [bx]; exact zero
    have sp : word u 4=word v 4 := congrArg (Value.get 64) keep.stack
    have arr : array u m=p := by unfold array at ptr ⊢; rw [sp]; exact ptr
    obtain ⟨w,path,bank,pos',len',idx,token,valid⟩ := nextToken u m st z (num.trans size) (by decide)
      (sp ▸ slot) (arr ▸ tokens) (fun h => False.elim (by omega))
    have ix : index w=1 := by rw [idx,ite_eq_left (by omega : 0<n)]; decide
    have t : ForwardSite.token .subsequent w=memLoad m p 32 := by simpa [show 0<n by omega,cell,arr] using token
    have countEq : length w=BitVec.ofNat 32 n := by unfold length word at num ⊢; rw [len']; exact num.trans size
    have keepPos : word w 5=word v 5 := congrArg (Value.get 64) (pos'.trans pos)
    exact ⟨w,lead.trans path,keep.trans bank,ix,countEq,ix ▸ (by change 1<n; omega),t,valid,
      congrArg (BitVec.setWidth 32) keepPos⟩

/-- Execute the selected forward and its 32,000-logit greedy scan on the
    enclosing caller stack. The successful prompt leaves stdin drained through
    the model and carries the real selected-token and memory facts to decode. -/
theorem sampleFresh {again v m p n session H files phase b W} (tokens : Tokens m p n) (two : 2≤n)
    (size : memLoad m (word v 4+92) 32=BitVec.ofNat 32 n) (rd : Readable m (word v 4+92) 4)
    (first : again=false → word v 14=p)
    (later : again=true → index v=0 ∧ Readable m (word v 4+8) 8 ∧ array v m=p)
    (window : InputWindow session H files phase m) (st : List (Frame KernelData))
    (input : ∀ w, Fresh again v w m p n → ForwardSite.Input (computeSite again) w m b W ∧
      Musl.Stdio.StackApart m files ([(word w 4-8,8)]++W)) :
    ∃ w out store, let s := computeSite again
      StepsLe Img.image (7+ForwardSite.budget s w m b W) (count again v m st) ((s.atPhase .finish Img.place_chat out store).withStack st) ∧
      Fresh again v w m p n ∧ ForwardSite.Sampled s w out m ∧
      KeptBytes m store ([(word w 4-8,8)]++W) ∧ InputWindow session H files phase store := by
  obtain ⟨w,front,state⟩ := fresh again v m st tokens two size rd first later
  obtain ⟨ready,apart⟩ := input w state
  obtain ⟨out,store,⟨j,bound,hops⟩,sampled,frame,drained⟩ := sampleWindow ready window apart
  exact ⟨w,out,store,front.trans ⟨j,bound,hops.append st⟩,state,sampled,frame,drained⟩

end ProvableZdr.Llama2c.ChatLoop.Assistant
