import ProvableZdr.Gate.Contracts.Wire.CreditBlockWire
import ProvableZdr.Gate.Contracts.Wire.BlockedPacketMonitor
import ProvableZdr.Gate.Contracts.Wire.ReturningPacket

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

/-- A credit-blocked write reserves its frame on its first packet, then
keeps that reservation and the advanced iterator on each positive resume. -/
theorem blocked_packet_endpoint {h e c w pre issued old ch f next b i stop bs}
    (inv : Invariant installed h e.before w)
    (p : PendingSend installed h e c w pre issued old ch f next b i)
    (call : e.call = some c) (pid : c.tid = pid1) (write : c.nr = 1)
    (packet : e.events = [.socketOutput ch.socket (.stream bs)]) (blocked : CreditBlock e.after c ch f stop)
    (grew : (monAt installed h).sentBytes < stop) (short : stop < f.encode.size)
    (copy : octets bs = f.encode.extract (monAt installed h).sentBytes stop)
    (connected : (socketHistory installed (history h)).connected = true)
    (live : (socketHistory installed (history h)).live = some ch.socket)
    (second : (socketHistory installed (history h)).creations = 2)
    (entry : ∃ z ∈ h.drop (pre.length+1), wireSyscallEntry issued z = true)
    (running : (monAt installed h).terminalKill = false)
    (kernel : PacketKernelUpdate e.before e.after) (machine : Control.MachineControl (h ++ [e]) e.after) :
    ∃ v, Effect installed h w e v ∧ planned installed (h ++ [e]) v = planned installed h w ++ (if (monAt installed h).sentBytes = 0 then [f] else []) ∧
      v.tail = some f := by
  obtain ⟨task,ent,it,found,phase,_⟩ := blocked.held
  obtain ⟨actor,noReturn⟩ := blocked_packet_call call pid found phase
  have frame := packet_kernel_facts inv.endpoint kernel
  have silent := nsm_silent (e := e) frame.nsm
  obtain ⟨file,fd,sid,peer⟩ := p.fd.2.2
  have target : file.target = .socket ch.socket := by
    cases ft : file.target <;> simp [installed,vsockAPI,ft] at sid
    rw [sid]
  have events : e.events.filterMap installed.vsock.output = [.stream ch.socket (octets bs)] := by rw [packet]; rfl
  have observed : let a := monAt installed h
      monAt installed (h ++ [e]) = {acceptBytes a (f.encode.extract a.sentBytes stop) with pos := a.pos+1} := by
    simp only [monAt,monitor,history,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change {observe installed (monAt installed h) e with pos := (monAt installed h).pos+1} = _
    rw [observe_blocked_packet call pid write noReturn fd target sid peer events silent running,copy]
    rfl
  dsimp only at observed
  obtain ⟨valid,session,count,windows⟩ := blocked_packet_monitor p grew (Nat.le_of_lt short) observed
  have attempts := packet_attempts_of_windows inv.endpoint.refined.attempts frame call pid write actor packet windows
  have input := write_return_inputs (h := h) call write actor packet silent
  have sources : SourcesExtend (rxAt installed pre) (rxAt installed (h ++ [e])) := by
    obtain ⟨rest,hist,_⟩ := p.origin
    rw [hist,List.append_assoc]
    exact packet_sources_extend ..
  have out := congrArg Channels.session (session_packet (h := h) actor packet p.channel)
  change rawAt installed (h ++ [e]) = rawAt installed h ++ octets bs at out
  rw [copy] at out
  obtain ⟨v,tail,delta,plan,_,unfinished,bytes⟩ := positive_packet_cursor inv p sources grew (Nat.le_of_lt short) out
  obtain ⟨held,rdy,idx,parse⟩ := unfinished short
  have wire := credit_block_wire inv p blocked frame entry actor packet input session count copy grew short
    (v := v) ⟨held,rdy,idx⟩ parse (fun _ => ⟨by rw [observed],by rw [observed]⟩)
  have low (a : Nat) (lo : 0x1000 ≤ a) (hi : a < 0x3000) := (frame.gateByte a).trans (inv.endpoint.memory.lowPagesClear a lo hi)
  obtain ⟨cuts,kill,life⟩ := blocked.cuts (w := v) inv.endpoint.refined.lifetime call pid write frame
    (inv.endpoint.memory.sendPending.frame session) low
  exact ⟨v,packet_effect inv p kernel call pid write actor packet connected live second valid cuts tail bytes
    ⟨fun _ => wire,attempts,machine,kill,life⟩ delta (.of_positive p plan),plan,held⟩

end ProvableZdr.Gate.Contracts.Wire
