import ProvableZdr.Gate.Contracts.Wire.AttestPacket
import ProvableZdr.Gate.Contracts.Wire.AttestChannel
import ProvableZdr.Gate.Proof.ReplyRefinement

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

theorem write_return_inputs {h : List Edge} {e c id bs}
    (call : e.call = some c) (write : c.nr = 1) (actor : e.actor = some pid1)
    (events : e.events = [.socketOutput id (.stream bs)]) (silent : installed.nsm.observe e = ([],[])) :
    rxAt installed (h ++ [e]) = rxAt installed h := by
  simp [rxAt, received, List.filterMap_append, call, write, actor, events, silent,
    bind, Option.bind, guard, failure, Alternative.failure]

end ProvableZdr.Gate.Contracts.Wire
