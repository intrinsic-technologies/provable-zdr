import ProvableZdr.Gate.Contracts.Wire.PacketEffect
import ProvableZdr.Gate.Contracts.Wire.ReturningPacketMonitor

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

/-- A returning packet extends the plan exactly when it first reserves the
frame, including on the resume that finishes a credit-limited REP. -/
theorem returning_packet_endpoint {h s w e c pre issued old ch f next ready i stop bs value}
    (inv : Invariant installed h s w)
    (pending : PendingSend installed h e c w pre issued old ch f next ready i)
    (before : e.before = s)
    (handler : ReturningHandler s 0x400170 value [.socketOutput ch.socket (.stream bs)] e.decision)
    (step : Engine.step P s e.decision = .next e.after e.events)
    (call : e.call = some c) (write : c.nr = 1) (pid : c.tid = pid1)
    (grew : (monAt installed h).sentBytes < stop) (bound : stop ≤ f.encode.size)
    (copied : octets bs = f.encode.extract (monAt installed h).sentBytes stop)
    (connected : (socketHistory installed (history h)).connected = true)
    (live : (socketHistory installed (history h)).live = some ch.socket)
    (second : (socketHistory installed (history h)).creations = 2)
    (count : value.toInt = Int.ofNat stop)
    (entry : ∃ z ∈ h.drop (pre.length+1), wireSyscallEntry issued z = true)
    (running : (monAt installed h).terminalKill = false)
    (kernel : PacketKernelUpdate s e.after) (machine : Control.MachineControl (h ++ [e]) e.after) :
    ∃ v, Effect installed h w e v ∧
      planned installed (h ++ [e]) v = planned installed h w ++ (if (monAt installed h).sentBytes = 0 then [f] else []) := by
  subst s
  obtain ⟨cut,packet⟩ := returning_handler_cut handler step
  obtain ⟨actor,result⟩ := packet_call_result call pid cut
  have frame := packet_kernel_facts inv.endpoint kernel
  obtain ⟨valid,windows⟩ := returning_packet_monitor pending call pid write
    (result.trans (congrArg some count)) packet (nsm_silent (e := e) frame.nsm) running
    (inv.endpoint.memory.sendPending.sending pending.phase) grew bound copied
  have attempts := packet_attempts_of_windows inv.endpoint.refined.attempts frame call pid write actor packet windows
  have silent := nsm_silent (e := e) frame.nsm
  obtain ⟨pendingBound,returned⟩ := first_packet_return_refinement inv pending cut call write pid actor
    packet result count entry silent running frame.memory
  obtain ⟨rest,hist,_⟩ := pending.origin
  have sources : SourcesExtend (rxAt installed pre) (rxAt installed (h ++ [e])) := by
    rw [hist,List.append_assoc]
    exact packet_sources_extend ..
  have out := congrArg Channels.session (session_packet (h := h) actor packet pending.channel)
  change rawAt installed (h ++ [e]) = rawAt installed h ++ octets bs at out
  rw [copied] at out
  obtain ⟨v,tail,delta,plan,full,_,bytes⟩ := positive_packet_cursor inv pending sources grew bound out
  obtain ⟨kill,life⟩ := wrapper_return_process_cuts inv.endpoint.refined.lifetime cut (Or.inr rfl)
    call pid (Or.inl write) frame.taskKeys frame.groupKeys
  have low (a : Nat) (lo : 0x1000 ≤ a) (hi : a < 0x3000) :=
    (frame.gateByte a).trans (inv.endpoint.memory.lowPagesClear a lo hi)
  exact ⟨v,packet_effect inv pending kernel call pid write actor packet connected live second valid
    (wrapper_return_machine_cuts cut (Or.inr rfl) pendingBound low) tail bytes
    ⟨fun _ => returned v full,attempts,machine,kill,life⟩ delta (.of_positive pending plan),plan⟩

end ProvableZdr.Gate.Contracts.Wire
