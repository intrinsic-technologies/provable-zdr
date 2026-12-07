import ProvableZdr.Llama2c.ChatLoop.Output.PieceGame
import ProvableZdr.Llama2c.Img.Evals130
import ProvableZdr.Llama2c.Img.Evals133

namespace ProvableZdr.Llama2c.ChatLoop.Output.Limit
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img.Fn.chat
open Compute.Greedy (Site)
open ForwardSite (lookup)
set_option maxRecDepth 16000

noncomputable def finalLine (v : Regs) (m : KernelData) (st : List (Frame KernelData)) : Thread KernelData :=
  ⟨"chat",46,0,⟨v,b46 Img.place_chat,m⟩,st⟩
noncomputable def firstMore (v : Regs) (m : KernelData) (st : List (Frame KernelData)) : Thread KernelData :=
  ⟨"chat",23,0,⟨v,b23 Img.place_chat,m⟩,st⟩
noncomputable def promptTest (v : Regs) (m : KernelData) (st : List (Frame KernelData)) : Thread KernelData :=
  ⟨"chat",24,0,⟨v,b24 Img.place_chat,m⟩,st⟩

def position (s : Site) (v : Regs) : BitVec 32 := match s with | .initial => 1 | .subsequent => (word v 5).setWidth 32

noncomputable def more (s : Site) := match s with | .initial => firstMore | .subsequent => promptTest
def wantsUser (v : Regs) : Bool := (word v 14).setWidth 8 != (0 : BitVec 8)

private theorem check {s v m st bound} (rd : Readable m (word v 4+44) 4) (limit : memLoad m (word v 4+44) 32=bound) :
    ∃ w, StepsLe Img.image 2 (atAction s .next v m st)
      (if position s v==bound then finalLine w m st else more s w m st) ∧ Keep v w ∧ w[22]=v[22] := by
  have go : ∃ w, (atAction s .next v m st).blockStep Img.image=.next
      (if position s v==bound then finalLine w m st else more s w m st) ∧ Keep v w ∧ w[22]=v[22] := by
    unfold word at rd limit
    cases s <;> simp only [atAction,nextLabel,nextBody,Thread.blockStep_enter lookup]
    all_goals first | rw [b22_eval] | rw [b45_eval]
    all_goals rw [ite_eq_left rd,limit]
    all_goals simp only [cmpSpec_ZF,position,word]
    case initial =>
      by_cases hit : bound=1
      · have forward := beq_iff_eq.mpr hit
        have backward := beq_iff_eq.mpr hit.symm
        simp only [forward,backward,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
        exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
      · have forward : (bound==1)=false := by simpa using hit
        have backward : (1==bound)=false := by simpa using Ne.symm hit
        simp only [forward,backward,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
        exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    case subsequent =>
      by_cases hit : bound=(v[5].get 64).setWidth 32
      · have forward := beq_iff_eq.mpr hit
        have backward := beq_iff_eq.mpr hit.symm
        simp only [forward,backward,Bool.not_true,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
        exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
      · have forward : (bound==(v[5].get 64).setWidth 32)=false := by simpa using hit
        have backward : ((v[5].get 64).setWidth 32==bound)=false := by simpa using Ne.symm hit
        simp only [forward,backward,Bool.not_false,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
        exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  obtain ⟨w,step,rest⟩ := go
  exact ⟨w,StepsLe.blockAt lookup step (by cases s <;> decide),rest⟩

structure Advanced (s : Site) (v w : Regs) : Prop where
  stack : w[4]=v[4]
  position : (word w 5).setWidth 32=position s v
  bx : w[3]=v[3]
  length : w[12]=v[12]
  sampler : w[13]=v[13]
  turn : w[14]=v[14]
  token : w[15]=v[15]
  controls : savedControls w=savedControls v
  df : w[22]=v[22]

private theorem advance (s : Site) (v : Regs) (m : KernelData) (st : List (Frame KernelData)) :
    ∃ w, StepsLe Img.image 1 (more s v m st) (promptTest w m st) ∧ Advanced s v w := by
  cases s with
  | subsequent => exact ⟨v,(StepsLe.refl _ _).mono (by decide),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | initial =>
    have go : ∃ w, (firstMore v m st).blockStep Img.image=.next (promptTest w m st) ∧ Advanced .initial v w := by
      simp only [firstMore,Thread.blockStep_enter lookup,b23_eval,Thread.transfer_jump_local,Thread.enter_of_func lookup]
      exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨w,move,state⟩ := go
    exact ⟨w,StepsLe.blockAt lookup move (by decide),state⟩

private theorem branch (v : Regs) (m : KernelData) (st : List (Frame KernelData)) :
    ∃ w, StepsLe Img.image 2 (promptTest v m st)
      (if wantsUser v then Guide.start .again w m st else Assistant.choose w m st) ∧ Keep v w ∧ w[22]=v[22] := by
  have go : ∃ w, (promptTest v m st).blockStep Img.image=.next
      (if wantsUser v then Guide.start .again w m st else Assistant.choose w m st) ∧ Keep v w ∧ w[22]=v[22] := by
    simp only [promptTest,Thread.blockStep_enter lookup,b24_eval,BitVec.and_self,Refine.testFlags_ZF,wantsUser,word]
    by_cases q : (v[14].get 64).setWidth 8=(0 : BitVec 8)
    · have yes := beq_iff_eq.mpr q
      simp only [bne,yes,Bool.not_true,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
      exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    · have no : ((v[14].get 64).setWidth 8 == (0 : BitVec 8))=false := by simpa using q
      simp only [bne,no,Bool.not_false,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
      exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  obtain ⟨w,step,state⟩ := go
  exact ⟨w,StepsLe.blockAt lookup step (by decide),state⟩

/-- At both loop copies, a release position of 512 reaches the trailing
    putchar. Earlier positions test the low byte of R14 and enter the
    repeated user guide or select the next model token. -/
theorem release (s : Site) (v : Regs) (m : KernelData) (st : List (Frame KernelData))
    (rd : Readable m (word v 4+44) 4) (limit : memLoad m (word v 4+44) 32=512) :
    ∃ w, StepsLe Img.image 5 (atAction s .next v m st)
      (if position s v==512 then finalLine w m st else if wantsUser v then Guide.start .again w m st else Assistant.choose w m st) ∧
      (position s v=512 → Keep v w ∧ w[22]=v[22]) ∧ (position s v≠512 → Advanced s v w) := by
  obtain ⟨u,path,k,df⟩ := check (s:=s) (st:=st) rd limit
  by_cases done_ : position s v=512
  · simp only [done_,beq_self_eq_true,↓reduceIte] at path ⊢
    exact ⟨u,path.mono (by decide),fun _ => ⟨k,df⟩,fun h => (h rfl).elim⟩
  · simp only [beq_iff_eq,done_,↓reduceIte] at path ⊢
    obtain ⟨x,step,a⟩ := advance s u m st
    obtain ⟨w,hop,end_,bits⟩ := branch x m st
    have turn : wantsUser x=wantsUser v := by unfold wantsUser word; rw [a.turn,k.2.2.2.2.2.1]
    rw [turn] at hop
    have posEq : position s u=position s v := by cases s <;> simp only [position,word,k.2.2.1]
    refine ⟨w,(path.trans step).trans hop,fun h => h.elim,fun _ => ?_⟩
    rcases end_ with ⟨bx,sp,bp,len,sam,eot,token,ctrl⟩
    exact ⟨sp.trans (a.stack.trans k.2.1),(congrArg (fun r : Value => (r.get 64).setWidth 32) bp).trans (a.position.trans posEq),
      bx.trans (a.bx.trans k.1),len.trans (a.length.trans k.2.2.2.1),sam.trans (a.sampler.trans k.2.2.2.2.1),
      eot.trans (a.turn.trans k.2.2.2.2.2.1),token.trans (a.token.trans k.2.2.2.2.2.2.1),
      ctrl.trans (a.controls.trans k.2.2.2.2.2.2.2),bits.trans (a.df.trans df)⟩

end ProvableZdr.Llama2c.ChatLoop.Output.Limit
