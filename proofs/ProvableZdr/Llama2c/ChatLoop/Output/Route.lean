import ProvableZdr.Llama2c.ChatLoop.Output.Compare
import ProvableZdr.Llama2c.Img.Evals134
import ProvableZdr.Llama2c.Img.Evals135

namespace ProvableZdr.Llama2c.ChatLoop.Output
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.chat
open ForwardSite (lookup)
open Compute.Greedy (Site)
set_option maxRecDepth 16000

inductive Action | next | newline | piece deriving DecidableEq

def action (more stop : Bool) : Action := if stop then .newline else if more then .next else .piece
def nextLabel : Site → Nat | .initial => 22 | .subsequent => 45
def newlineLabel : Site → Nat | .initial => 21 | .subsequent => 44
noncomputable def nextBody : Site → Placement → Body KernelData | .initial => b22 | .subsequent => b45
noncomputable def newlineBody : Site → Placement → Body KernelData | .initial => b21 | .subsequent => b44
noncomputable def atAction (s : Site) (a : Action) (v : Regs) (m : KernelData) (st : List (Frame KernelData)) : Thread KernelData :=
  match a with
  | .next => ⟨"chat",nextLabel s,0,⟨v,nextBody s Img.place_chat,m⟩,st⟩
  | .newline => ⟨"chat",newlineLabel s,0,⟨v,newlineBody s Img.place_chat,m⟩,st⟩
  | .piece => (Decode.Lookup.block s .index v m).withStack st

def jumpLabel : Site → Nat | .initial => 55 | .subsequent => 51
noncomputable def jumpBody : Site → Placement → Body KernelData | .initial => b55 | .subsequent => b51
noncomputable def suppressed (s : Site) (v : Regs) (m : KernelData) (st : List (Frame KernelData)) : Thread KernelData :=
  ⟨"chat",jumpLabel s,0,⟨v,jumpBody s Img.place_chat,m⟩,st⟩

/-- On the subsequent forced-token path the compiler copies ECX's greedy
    choice to R15D for the following iteration, even when the choice is EOS. -/
def r15 (s : Site) (more : Bool) (v : Regs) : Value :=
  match s, more with
  | .subsequent,true => ⟨64,((word v 1).setWidth 32).setWidth 64⟩
  | _,_ => v[15]

structure Passed (s : Site) (more : Bool) (v w : Regs) : Prop where
  kept : Assistant.LoopKept v w
  bx : w[3]=v[3]
  bp : w[5]=v[5]
  count : w[12]=v[12]
  next : w[1]=v[1]
  previous : w[15]=r15 s more v

private theorem eosTest (s : Site) (more : Bool) (v : Regs) (m : KernelData) (st : List (Frame KernelData)) :
    ∃ w, StepsLe Img.image 3 (test s more v m st)
      (if more && !(eos s v) then suppressed s w m st else atAction s (action more (eos s v)) w m st) ∧
      Passed s more v w := by
  have step : ∃ w, (test s more v m st).blockStep Img.image=.next
      (if more && !(eos s v) then suppressed s w m st else atAction s (action more (eos s v)) w m st) ∧
      Passed s more v w := by
    generalize eq : eos s v=flag
    cases s <;> cases more <;> simp only [test,testLabel,testBody,Thread.blockStep_enter lookup]
    all_goals first | rw [b20_eval] | rw [b54_eval] | rw [b43_eval] | rw [b50_eval]
    all_goals simp only [cmpSpec_ZF]
    all_goals unfold eos Site.index word at eq
    all_goals cases flag <;> simp only [eq,Bool.false_eq_true,Bool.not_false,Bool.not_true,Bool.and_false,
      Bool.false_and,Bool.true_and,action,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    all_goals exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨w,one,rest⟩ := step
  exact ⟨w,StepsLe.blockAt lookup one (by cases s <;> cases more <;> decide),rest⟩

private theorem jumpBank (s : Site) (v : Regs) : v.select (RegMap.args (entryMap (live (jumpLabel s))) 55)=v := by
  have id : ∀ j : Fin Reg.count, (RegMap.args (entryMap (live (jumpLabel s))) 55)[j]=j := by cases s <;> decide +kernel
  apply Vector.ext; intro i hi
  simp only [Values.getElem_select]
  exact congrArg (fun j : Fin Reg.count => v[j]) (id ⟨i,hi⟩)

private theorem skip (s : Site) (v : Regs) (m : KernelData) (st : List (Frame KernelData)) :
    StepsLe Img.image 1 (suppressed s v m st) (atAction s .next v m st) := by
  have step : (suppressed s v m st).blockStep Img.image=.next (atAction s .next v m st) := by
    cases s <;> simp only [suppressed,jumpLabel,jumpBody,Thread.blockStep_enter lookup]
    all_goals first | rw [b55_eval] | rw [b51_eval]
    all_goals simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    case initial => exact congrArg (fun w => Thread.Outcome.next (atAction .initial .next w m st)) (jumpBank .initial v)
    case subsequent => exact congrArg (fun w => Thread.Outcome.next (atAction .subsequent .next w m st)) (jumpBank .subsequent v)
  exact StepsLe.blockAt lookup step (by cases s <;> decide)

/-- From the linked greedy scan, branch to decode exactly for an exhausted
    prompt and non-EOS ForwardSite.sample, to putchar for EOS, or directly to the loop
    limit test. Retain the values used by decode and the next token choice. -/
theorem route (s : Site) (v : Regs) (m : KernelData) (st : List (Frame KernelData))
    (i : (Assistant.index v).toNat<2^31) (n : (Assistant.length v).toNat<2^31) :
    ∃ w, StepsLe Img.image 6 ((s.atPhase .finish Img.place_chat v m).withStack st)
      (atAction s (action (pending v) (eos s v)) w m st) ∧ Passed s (pending v) v w := by
  obtain ⟨u,lead,kept,cx,df⟩ := tested s v m st i n
  have stop : eos s u=eos s v := by cases s <;> simp only [eos,Site.index,word,kept.2.2.2.2.2.2.1,cx]
  obtain ⟨w,check,pass⟩ := eosTest s (pending v) u m st
  rw [stop] at check
  have old : r15 s (pending v) u=r15 s (pending v) v := by cases s <;> cases pending v <;> simp only [r15,word,cx,kept.2.2.2.2.2.2.1]
  have bank : Assistant.LoopKept v u := ⟨kept.2.1,kept.2.2.2.2.1,kept.2.2.2.2.2.1,kept.2.2.2.2.2.2.2,df⟩
  refine ⟨w,?_,bank.trans pass.kept,pass.bx.trans kept.1,pass.bp.trans kept.2.2.1,
    pass.count.trans kept.2.2.2.1,pass.next.trans cx,pass.previous.trans old⟩
  by_cases h : (pending v && !(eos s v))=true
  · rw [ite_eq_left h] at check
    obtain ⟨more,notEOS⟩ := Bool.and_eq_true_iff.mp h
    have no : eos s v=false := by cases q : eos s v <;> simp_all
    rw [more,no]
    exact (lead.trans check).trans (skip s w m st)
  · rw [ite_eq_right h] at check
    exact (lead.trans check).mono (by decide)

end ProvableZdr.Llama2c.ChatLoop.Output
