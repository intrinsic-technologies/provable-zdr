import ProvableZdr.Llama2c.Certificates.ChatCode.RegisteredExt

namespace ProvableZdr.Llama2c.Certificates.ChatCode.ReplayLocality

open X86Proofs.VM LinuxUser LinuxUserProofs.VM
open Img RegisteredExt Closure ReachExt Mallocng.ScratchDepth.Interior

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

namespace Exit
chat_locality exit 12
end Exit

namespace UnderscoreExit
chat_locality _Exit 6
end UnderscoreExit

namespace Dtors
chat_locality __do_global_dtors_aux 6
end Dtors

/-- Timer locality for an actual linked block, including the exit-only code
    and the restricted block domain of printf_core. -/
def ChatBlockLocal : Prop :=
  ∀ {f e b body}, chatAllocMember f → image.entry f = some e →
    chatReach f b → e.func.blocks b = some body → ExpiryLocal code body

theorem chatBlockLocal : ChatBlockLocal := by
  intro f e b body member found reach block
  rcases member with chat | alloc
  · by_cases registered : f ∈ registeredChatFullNames
    · exact (chatRegisteredFull_of_mem f registered).locality e found b reach body block
    by_cases alloc : f ∈ allocatorNames
    · exact (allocatorRegistered f alloc).locality e found b body block
    have cover : chatNames.all (fun g => decide (g ∈ registeredChatFullNames ∨ g ∈ allocatorNames ∨
        g = "exit" ∨ g = "_Exit" ∨ g = "__do_global_dtors_aux")) = true := by decide +kernel
    rcases of_decide_eq_true (List.all_eq_true.mp cover f chat) with covered | covered | rfl | rfl | rfl
    · exact (registered covered).elim
    · exact (alloc covered).elim
    · cases Option.some.inj ((show image.entry "exit" = some ⟨Fn.exit.fn, place_exit⟩ from rfl).symm.trans found)
      exact Exit.blocks b body block
    · cases Option.some.inj ((show image.entry "_Exit" = some ⟨Fn._Exit.fn, place__Exit⟩ from rfl).symm.trans found)
      exact UnderscoreExit.blocks b body block
    · cases Option.some.inj ((show image.entry "__do_global_dtors_aux" =
          some ⟨Fn.__do_global_dtors_aux.fn, place___do_global_dtors_aux⟩ from rfl).symm.trans found)
      exact Dtors.blocks b body block
  · exact (allocatorRegistered f alloc).locality e found b body block

end ProvableZdr.Llama2c.Certificates.ChatCode.ReplayLocality
