import ProvableZdr.Llama2c.ChatLoop.Output.Calls

namespace ProvableZdr.Llama2c.ChatLoop.Output
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img.Fn.chat
open Compute.Greedy (Site)
open ForwardSite (lookup)
set_option maxRecDepth 16000

noncomputable def continuation (s : Site) (op : Operation) (v : Regs) (m : KernelData) (st : List (Frame KernelData)) :=
  match op with
  | .print => (Decode.Filter.block s .flush v m).withStack st
  | .flush => atAction s .next v m st

/-- The later copy reloads the same sampled token from the caller's slot,
    into ECX for the flush or into R15D for the next iteration. -/
structure Reloaded (s : Site) (op : Operation) (v w : Regs) (sample : BitVec 32) : Prop where
  loop : Assistant.LoopKept v w
  bx : w[3]=v[3]
  bp : w[5]=v[5]
  count : w[12]=v[12]
  prev : s=.initial ∨ op=.print → w[15]=v[15]
  choice : s=.subsequent → match op with
    | .print => (word w 1).setWidth 32=sample
    | .flush => word w 15=sample.setWidth 64

theorem afterReturn (s : Site) (op : Operation) (v : Regs) (m : KernelData) (st : List (Frame KernelData))
    (sample : BitVec 32) (saved : s=.subsequent → Readable m (word v 4+64) 4 ∧ memLoad m (word v 4+64) 32=sample) :
    ∃ w, StepsLe Img.image 2 (returned s op v m st) (continuation s op w m st) ∧ Reloaded s op v w sample := by
  cases s with
  | initial =>
    have same : Reloaded .initial op v v sample := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,fun _ => rfl,fun h => nomatch h⟩
    cases op with
    | print => exact ⟨v,(StepsLe.refl _ _).mono (by decide),same⟩
    | flush =>
      have bank : v.select (RegMap.args (entryMap (live 80)) 55)=v := by
        have id : ∀ j : Fin Reg.count, (RegMap.args (entryMap (live 80)) 55)[j]=j := by decide +kernel
        apply Vector.ext; intro i hi; simp only [Values.getElem_select]
        exact congrArg (fun j : Fin Reg.count => v[j]) (id ⟨i,hi⟩)
      have move : (returned .initial .flush v m st).blockStep Img.image=.next (continuation .initial .flush v m st) := by
        simp only [returned,returnLabel,returnBody,Thread.blockStep_enter lookup,b80_eval,Thread.transfer_jump_local,
          Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
        exact congrArg (fun w => Thread.Outcome.next (continuation .initial .flush w m st)) bank
      exact ⟨v,StepsLe.blockAt lookup move (by decide),same⟩
  | subsequent =>
    obtain ⟨rd,value⟩ := saved rfl
    unfold word at rd value
    have move : ∃ w, (returned .subsequent op v m st).blockStep Img.image=.next (continuation .subsequent op w m st) ∧
        Reloaded .subsequent op v w sample := by
      cases op <;> simp only [returned,returnBody,returnLabel,Thread.blockStep_enter lookup]
      all_goals first | rw [b66_eval] | rw [b68_eval]
      all_goals rw [ite_eq_left rd,value,Thread.transfer_jump_local,Thread.enter_of_func lookup]
      case print =>
        exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,fun _ => rfl,fun _ => by simp [word,Value.get]⟩
      case flush =>
        refine ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,?_,fun _ => rfl⟩
        rintro (h|h) <;> cases h
    obtain ⟨w,step,post⟩ := move
    exact ⟨w,StepsLe.blockAt lookup step (by cases op <;> decide),post⟩

end ProvableZdr.Llama2c.ChatLoop.Output
