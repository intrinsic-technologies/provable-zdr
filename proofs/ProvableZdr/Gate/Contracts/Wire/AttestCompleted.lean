import ProvableZdr.Gate.Contracts.Wire.WrapperCut
import ProvableZdr.Gate.Contracts.Wire.AttestSent

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

/-- The last wire CALL is still the issuing CALL on a returning socket
edge. The matching syscall entry separates that packet from its quiet prefix. -/
theorem send_return_origin {m h e c w pre issued old ch f next b j}
    (p : PendingSend m h e c w pre issued old ch f next b j)
    (entry : ∃ z ∈ h.drop (pre.length+1), wireSyscallEntry issued z = true) :
    LastWireCall (h ++ [e]) pre issued m.vsock := by
  apply p.origin.snoc_after_entry e entry
  intro _ ran
  obtain ⟨i,hi⟩ := ran
  have it := p.iterator
  simp [hi] at it

/-- At the live write-return instruction, the handler's register result
and the completed socket observation give the returned-send cut. -/
theorem returned_send_at_write_ret {m h e c w pre issued old ch f next b j file socket bs ret} {v : Cursor}
    (p : PendingSend m h e c w pre issued old ch f next b j)
    (entry : ∃ z ∈ h.drop (pre.length+1), wireSyscallEntry issued z = true)
    (call : e.call = some c) (parent : c.tid = pid1) (write : c.nr = 1)
    (returned : c.result = some ret)
    (pc : e.after.RIP.toNat = ReleasePC.writeRet) (rax : (e.after.regValue .rax).toInt = ret)
    (fd : e.callFile c = some file) (target : file.target = .socket socket)
    (sid : m.vsock.socketId file = some ch.socket) (peer : m.vsock.peer e.before file = some (3,5000))
    (events : e.events.filterMap m.vsock.output = [.stream ch.socket bs]) (nsm : m.nsm.observe e = ([],[]))
    (live : (monAt m h).terminalKill = false) (inv : Invariant m h e.before w)
    (cursor : ret = Int.ofNat f.encode.size → v.tail = none ∧ v.ready = b ∧ v.next = j)
    (record : SendRecord e.after (rxAt m (h ++ [e])) f next old) :
    ReturnedSend m (h ++ [e]) e.after v e ret f next := by
  refine ⟨?_, fun _ => rax, ?_, ?_, ?_⟩
  · refine ⟨h,pre,issued,[],old,w,ch,b,j,c,rfl,send_return_origin p entry,call,parent,write,returned,p,?_⟩
    intro eq
    obtain ⟨tail,ready,index⟩ := cursor eq
    refine ⟨tail,ready,index,?_,?_⟩
    · intro running
      have phase := observed_full_send_phase call parent write (eq ▸ returned) fd target sid peer events nsm live p.phase (inv.endpoint.memory.sendPending.sending p.phase) running
      simpa [monAt, monitor, history, List.foldl_append] using phase
    · rw [if_neg (pc ▸ (by decide : ReleasePC.writeRet ≠ ReleasePC.repCommitted))]
      exact record
  · intro doc
    exact False.elim ((by decide : ReleasePC.writeRet ≠ ReleasePC.documentCmp) (pc.symm.trans doc))
  · intro jump
    rw [pc] at jump
    exact False.elim ((by decide : ReleasePC.writeRet ∉ ReleasePC.writeJumps) jump)
  · intro rep
    rw [pc] at rep
    exact absurd rep (by decide)

end ProvableZdr.Gate.Contracts.Wire
