import ProvableZdr.Gate.Contracts.Wire.AttestCompleted
import ProvableZdr.Gate.Contracts.Wire.AttestPacketReturn
import ProvableZdr.Gate.Proof.NetworkWire
import ProvableZdr.Gate.Contracts.Wire.Nonrun
import LinuxUserProofs.VM.Timer

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser LinuxUserProofs Wire

/-- At a parked writer, the previous socket result belongs to the saved RAX.
This archive does not require user mode, so it also covers the interval from
the blocked write's resume to the next schedule of its RET. -/
structure ParkedWriteResult (h : List Edge) (s : KernelState) (w : Cursor) (ctx : LinuxUser.Machine.ThreadContext) : Prop where
  completed : ∃ pre finish post callPre issued old atReturn ch f next b j c,
    h = pre ++ finish :: post ∧ LastWireCall h callPre issued installed.vsock ∧
    finish.call = some c ∧ c.tid = pid1 ∧ c.nr = 1 ∧ c.result = some (ctx.get .rax).toInt ∧
    PendingSend installed pre finish c atReturn callPre issued old ch f next b j ∧
    ((ctx.get .rax).toInt = Int.ofNat f.encode.size → w.tail = none ∧ w.ready = b ∧ w.next = j ∧
      (next ≠ .paused → (monAt installed h).session.phase = next) ∧ SendRecord s (rxAt installed h) f next old)

/-- A successful stream completion archives the source frame and successor
cursor at the parked context, including an exhausted REP counter. -/
theorem packet_parked_result {h e c w pre issued old ch f next b j} {ctx : LinuxUser.Machine.ThreadContext} {v : Cursor} {file socket bytes}
    (inv : Invariant installed h e.before w)
    (p : PendingSend installed h e c w pre issued old ch f next b j)
    (entry : ∃ z ∈ h.drop (pre.length + 1), wireSyscallEntry issued z = true)
    (call : e.call = some c) (pid : c.tid = pid1) (write : c.nr = 1)
    (result : c.result = some (ctx.get .rax).toInt)
    (fd : e.callFile c = some file) (target : file.target = .socket socket)
    (sid : installed.vsock.socketId file = some ch.socket) (peer : installed.vsock.peer e.before file = some (3,5000))
    (events : e.events.filterMap installed.vsock.output = [.stream ch.socket bytes])
    (nsm : installed.nsm.observe e = ([],[])) (live : (monAt installed h).terminalKill = false)
    (cursor : (ctx.get .rax).toInt = Int.ofNat f.encode.size → v.tail = none ∧ v.ready = b ∧ v.next = j)
    (record : SendRecord e.after (rxAt installed (h ++ [e])) f next old) :
    ParkedWriteResult (h ++ [e]) e.after v ctx := by
  refine ⟨⟨h,e,[],pre,issued,old,w,ch,f,next,b,j,c,rfl,send_return_origin p entry,call,pid,write,result,p,?_⟩⟩
  intro full
  obtain ⟨tail,ready,index⟩ := cursor full
  refine ⟨tail,ready,index,?_,record⟩
  intro running
  have phase := observed_full_send_phase call pid write (full ▸ result) fd target sid peer events nsm live p.phase
    (inv.endpoint.memory.sendPending.sending p.phase) running
  simpa [monAt,monitor,history,List.foldl_append] using phase

end ProvableZdr.Gate.Contracts.Reply
