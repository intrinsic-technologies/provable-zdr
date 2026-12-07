import ProvableZdr.Gate.Proof.ReceiveArgs
import ProvableZdr.Gate.Contracts.Wire.FrameExecution
import ProvableZdr.Gate.Contracts.Wire.ReadyPath
import ProvableZdr.Gate.Contracts.Wire.ReadyZero
import ProvableZdr.Gate.Contracts.Wire.FrameError
import ProvableZdr.Gate.Contracts.Wire.ReturningPacket

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser Wire

/-- The accepted outcomes of a REP syscall. The bounds and copy use the
cumulative offset, including packets sent after rescheduling the writer. -/
inductive WriteOutcome (h : List Edge) (e : Edge) (c : Call) (ch : SessionFd) (f : Frame) : Prop where
  | wait (empty : e.events = []) (blocked : CreditBlock e.after c ch f (monAt installed h).sentBytes) :
      WriteOutcome h e c ch f
  | prefixPacket {stop bytes} (packet : e.events = [.socketOutput ch.socket (.stream bytes)])
      (cut : CreditBlock e.after c ch f stop) (grew : (monAt installed h).sentBytes < stop)
      (short : stop < f.encode.size) (copy : octets bytes = f.encode.extract (monAt installed h).sentBytes stop) :
      WriteOutcome h e c ch f
  | failed {value} (handler : ReturningHandler e.before 0x400170 value [] e.decision)
      (short : value.toInt < Int.ofNat f.encode.size) (machine : Control.MachineControl (h ++ [e]) e.after) :
      WriteOutcome h e c ch f
  | returned {stop bytes value} (handler : ReturningHandler e.before 0x400170 value [.socketOutput ch.socket (.stream bytes)] e.decision)
      (count : value.toInt = Int.ofNat stop) (grew : (monAt installed h).sentBytes < stop)
      (bound : stop ≤ f.encode.size) (copy : octets bytes = f.encode.extract (monAt installed h).sentBytes stop)
      (machine : Control.MachineControl (h ++ [e]) e.after) : WriteOutcome h e c ch f

theorem packet_effect {h e c w pre issued old ch f next b j}
    (inv : Invariant installed h e.before w) (p : PendingSend installed h e c w pre issued old ch f next b j)
    (call : e.call = some c) (pid : c.tid = pid1) (write : c.nr = 1)
    (entry : ∃ z ∈ h.drop (pre.length+1), wireSyscallEntry issued z = true)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (kernel : PacketKernelUpdate e.before e.after) (outcome : WriteOutcome h e c ch f) :
    ∃ v, Effect installed h w e v ∧
      (planned installed (h ++ [e]) v = planned installed h w ∨
        planned installed (h ++ [e]) v = planned installed h w ++ [f]) ∧ (installed.nsm.observe e).1 = [] := by
  obtain ⟨connected,live,second⟩ := SocketRoute.live_session_socket installed h inv.endpoint.channels.sockets p.channel
  have running := sending_no_terminal_kill installed h p.phase
  have silent := congrArg Prod.fst (nsm_silent (e := e) (packet_kernel_facts inv.endpoint kernel).nsm)
  have policy {v} (plan : planned installed (h ++ [e]) v = planned installed h w ++
      (if (monAt installed h).sentBytes = 0 then [f] else [])) :
      planned installed (h ++ [e]) v = planned installed h w ∨ planned installed (h ++ [e]) v = planned installed h w ++ [f] := by
    split at plan
    · exact .inr plan
    · exact .inl (by simpa only [List.append_nil] using plan)
  cases outcome with
  | wait empty blocked =>
    obtain ⟨effect,plan,_⟩ := ready_stalled_effect inv p call pid write empty blocked entry kernel
    exact ⟨w,effect,.inl plan,silent⟩
  | prefixPacket events blocked grew short copy =>
    obtain ⟨v,effect,plan,_⟩ := blocked_packet_endpoint inv p call pid write events blocked grew short
      copy connected live second entry running kernel (credit_block_machine inv kernel blocked)
    exact ⟨v,effect,policy plan,silent⟩
  | failed handler short machine =>
    obtain ⟨cut,empty⟩ := returning_handler_cut handler step
    obtain ⟨effect,plan,_⟩ := frame_error_effect inv p entry call pid write cut short empty kernel machine
    exact ⟨w,effect,.inl plan,silent⟩
  | returned handler count grew bound copy machine =>
    obtain ⟨v,effect,plan⟩ := returning_packet_endpoint inv p rfl handler step call write pid grew bound copy
      connected live second count entry running kernel machine
    exact ⟨v,effect,policy plan,silent⟩

end ProvableZdr.Gate.Contracts.Reply
