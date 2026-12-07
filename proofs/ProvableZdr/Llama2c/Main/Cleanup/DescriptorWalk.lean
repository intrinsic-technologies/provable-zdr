import ProvableZdr.Llama2c.Main.Cleanup.DescriptorGuard
import ProvableZdr.Llama2c.Main.Cleanup.CloseSpan

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer.Descriptor
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Mallocng.ScratchDepth.Interior Llama2c.RunState

noncomputable def cost (l : Launch) := callsBudget Img.image "close" (Close.spec Img.code) 0+1+armedCount l.initial.external

/-- Admit close on the real fd-3 guard's successor. Return from its
    empty-stack native execution using the actual saved destructor frames. -/
theorem body (l : Launch) : DescriptorBody l (cost l) := by
  intro row H before entry x J t v m rs reserve c cut at_ prior span pre enters link fd file ag run only post next
  have input : Close.ModelCall l c := ⟨by change Musl.CallsReady m; rw [←show x.machine.external=m from pre.2.1]; exact pre.2.2.1.ready,fd,file⟩
  have finish : Finish l c before (atPrefix l row) reserve := by
    intro q z u o seen i y path pc agree active ret out go back running one
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,tag,_⟩ := out.1
    have pop := actionPop (a:=Free.Action.fd) (tag.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩ : Value)) link))
    have known := post o seen out
    have hist := Gap.advance path.history path.state (pc.facts path.state).1 go
    obtain ⟨ds,where_,steps⟩ := path.history
    have ex := rowPrefixNext (where_.symm ▸ steps.exhausted) (path.state.symm ▸ (step_next go).1)
    exact resumeWrapper (a:=Free.Action.fd) cut at_ prior hist path.memory agree active ret pop
      ex.1 ex.2 back running one known known next
  obtain ⟨u,opened,seg⟩ := Close.contract.budget 0 (v,m) v _ (Nat.le_refl _) pre []
  have empty := Thread.enterFn_stack_eq opened
  have full : Thread.enterFn Img.image "close" v x.machine.external Outer=some (under u Outer) := by
    rw [Thread.enterFn_stack (stack:=[]) Outer,opened]; simp [under,empty]
  have same := Option.some.inj (full.symm.trans enters)
  have live : Running x l.tid (under u Outer) := same.symm ▸ run
  have member : graph.InFunction Outer (under u Outer) := by
    obtain ⟨_,_,_,_,rfl⟩ := Thread.enterFn_eq_some opened
    exact ⟨show graph.Member "close" from by decide +kernel,.root⟩
  obtain ⟨_,progress,_,start⟩ := seg _ _ l.tid run.current only _ ReplyHistory []
  apply (sectionSpan input link finish).prepend (n:=callsBudget Img.image "close" (Close.spec Img.code) 0+1)
  · exact ⟨span,.user ag live only (.start u) member (progress.callSteps _ [] _ start)⟩
  · exact Nat.add_le_add_left span.armed _

end ProvableZdr.Llama2c.Main.Cleanup.Transformer.Descriptor
