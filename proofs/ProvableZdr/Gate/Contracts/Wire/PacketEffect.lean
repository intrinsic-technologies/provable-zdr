import ProvableZdr.Gate.Contracts.Wire.AttestPacketReturn
import ProvableZdr.Gate.Contracts.Wire.PacketEdge
import ProvableZdr.Gate.Contracts.Wire.PacketCursor

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

/-- Assemble the endpoint fields common to a returning or credit-blocked
packet, once the corresponding cuts and refinement have been established. -/
theorem packet_effect {h e c w pre issued old ch f next b i bs v}
    (inv : Invariant installed h e.before w) (p : PendingSend installed h e c w pre issued old ch f next b i)
    (kernel : PacketKernelUpdate e.before e.after) (call : e.call = some c) (pid : c.tid = pid1)
    (write : c.nr = 1) (actor : e.actor = some pid1) (packet : e.events = [.socketOutput ch.socket (.stream bs)])
    (connected : (socketHistory installed (history h)).connected = true)
    (live : (socketHistory installed (history h)).live = some ch.socket)
    (second : (socketHistory installed (history h)).creations = 2)
    (valid : (monAt installed (h ++ [e])).valid = (monAt installed h).valid)
    (cuts : MachineCuts installed (h ++ [e]) e.after v) (tail : TailSource installed (h ++ [e]) v.tail)
    (bytes : (rawAt installed (h ++ [e])).toList <+: (planned installed (h ++ [e]) v).flatMap (fun g => g.encode.toList))
    (refined : Refinement installed (h ++ [e]) e.after v)
    (delta : WireDelta (rxAt installed (h ++ [e])) (planned installed h w) w (planned installed (h ++ [e]) v) v)
    (sync : Pid1Entries.Reply.SendSync installed h w e v) :
    Effect installed h w e v := by
  have frame := packet_kernel_facts inv.endpoint kernel
  have silent := nsm_silent (e := e) frame.nsm
  have input := write_return_inputs (h := h) call write actor packet silent
  refine ⟨first_packet_edge_facts inv p kernel call pid write,⟨cuts,tail,
    first_packet_channels inv.endpoint.channels call write actor packet p.channel connected live second,
    ?_,bytes,?_,frame.sockets,?_,refined,frame.quiet,frame.process,frame.kvm⟩,
    packet_sources_extend ..,first_packet_overflow inv p,delta,
    inv.index_of_sync delta sync⟩
  · exact valid.trans inv.endpoint.monitor
  · rw [input]; simpa [NSMRequestsOk,nsmRequests,silent] using inv.endpoint.nsm
  · intro ⟨past,mem,overflow⟩
    rcases List.mem_append.mp mem with prior | last
    · have paused := (inv.endpoint.overflow ⟨past,prior,overflow⟩).1
      rw [p.phase] at paused; contradiction
    · obtain rfl := List.mem_singleton.mp last
      obtain ⟨other,_,lookup,_,nr,_⟩ := overflow
      obtain rfl := Option.some.inj (call.symm.trans lookup)
      omega

end ProvableZdr.Gate.Contracts.Wire
