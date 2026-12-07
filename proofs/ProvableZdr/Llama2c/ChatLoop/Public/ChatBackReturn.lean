import ProvableZdr.Llama2c.ChatLoop.Public.ChatBack
import ProvableZdr.Llama2c.Main.LegPlans.Sites
import ProvableZdr.Llama2c.Img.Instrs
import ProvableZdr.Llama2c.Game.CutExtra

namespace ProvableZdr.Llama2c.ChatLoop.Public
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete Mallocng

/-- The outer RET selects main block 26. Recover the registers for the
    shared RowReturn.extra field directly from agreement at that block. -/
theorem MainFrame.rowExtra {l : Launch} {ds H o t sorted tp outer}
    (frame : MainFrame (heapEnv l) l.ports.model tp H o t sorted)
    (back : ThreadRel Img.instrs 0 (Main.LegPlans.Site.chat.back o outer) (atPrefix l ds)) :
    CutExtra .chatBack l ds H (atPrefix l ds) := by
  apply frame.chatBack back.store rfl rfl
  · exact congrArg (Value.get 64) (back.boundary.at_knows 4 4
      (by change (4,4) ∈ entryMap (Img.Fn.main.live 26); decide +kernel)).2
  · exact congrArg (Value.get 64) (back.boundary.at_knows 3 3
      (by change (3,3) ∈ entryMap (Img.Fn.main.live 26); decide +kernel)).2
  · exact congrArg (Value.get 64) (back.boundary.at_knows 5 5
      (by change (5,5) ∈ entryMap (Img.Fn.main.live 26); decide +kernel)).2
  · unfold word
    rw [argsOf_get,LinuxUserProofs.VM.Reg.ofContext_capture]
    exact (congrArg (Value.get 64) (back.boundary.at_knows 53 53
      (by change (53,53) ∈ entryMap (Img.Fn.main.live 26); decide +kernel)).2).symm
  · rw [argsOf_get,LinuxUserProofs.VM.Reg.ofContext_capture]
    exact (congrArg (Value.get 1) (back.boundary.at_knows 22 22
      (by change (22,22) ∈ entryMap (Img.Fn.main.live 26); decide +kernel)).2).symm

/-- Recover the cut and its stack pop at the physical successor of chat's RET. -/
theorem atChatBackOfReturn {l : Launch} {entry finish o outer}
    (back : ThreadRel Img.instrs 0 (Main.LegPlans.Site.chat.back o outer) (atPrefix l finish))
    (returned : (Call.mk (argsOf (Machine.ThreadContext.capture entry)) entry.external).Returns o)
    (ex : (Ladder.trace Spec.P l.initial finish).ending = .exhausted)
    (current : (atPrefix l finish).external.current = some l.tid)
    (user : ∃ t, (atPrefix l finish).external.task? l.tid = some t ∧ t.phase = .user)
    (safe : Spec.Llama2c.Safe l.initial (atPrefix l finish) l.tid l.ports) :
    At l .chatBack (atPrefix l finish) ∧ reg (atPrefix l finish) .rsp = reg entry .rsp + 8 := by
  obtain ⟨e,found,rip⟩ := back.boundary.rip
  change Img.image.entry "main" = some e at found
  have main : Img.image.entry "main" = some ⟨Img.Fn.main.fn,Img.place_main⟩ := rfl
  cases Option.some.inj (found.symm.trans main)
  refine ⟨⟨⟨⟨finish,ex,rfl⟩,current,user,rip⟩,trivial,safe⟩,?_⟩
  have stack : word o.values 4 = reg (atPrefix l finish) .rsp :=
    congrArg (Value.get 64) (back.boundary.at_knows 4 4
      (by change (4,4) ∈ entryMap (Img.Fn.main.live 26); decide +kernel)).2
  rw [←stack,returned.2.1]
  simp only [Call.rsp,word,argsOf_get]
  rfl

end ProvableZdr.Llama2c.ChatLoop.Public
