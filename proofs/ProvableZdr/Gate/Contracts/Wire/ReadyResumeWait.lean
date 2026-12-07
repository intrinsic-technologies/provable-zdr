import ProvableZdr.Gate.Contracts.Wire.ReadyCredit
import ProvableZdr.Gate.Contracts.Wire.ResumeBlock
import ProvableZdr.Gate.Contracts.Wire.ReadyContinuation
import ProvableZdr.Gate.Contracts.Wire.ReadyPath
import ProvableZdr.Gate.Contracts.Wire.ReadyZero

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUser.Syscalls.Socket.Message

/-- Recover the iterator, retained peer and kernel fields after an accepted resume
parks the writer again, including a resume that sent no bytes. -/
theorem frame_resumed_credit_block {h w s u es answers c pre issued old ch f next b i task entry iter sock peer q}
    (p : PendingSend installed h ⟨s,.resume pid1 answers,u,es⟩ c w pre issued old ch f next b i)
    (call : (Edge.mk s (.resume pid1 answers) u es).call = some c) (write : c.nr = 1)
    (found : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry (.socket (.vsock (.send iter))))
    (conn : Connected ⟨resumeKernel s.external task entry,answers,[],some [],Engine.cpuInfo P⟩ iter ch.socket sock peer q)
    (off : s.external.current ≠ some pid1) (short : q.sendSpace < iter.remaining) :
    let n := q.sendSpace
    let it := if n = 0 then iter else advance iter n
    let base := if n = 0 then s.external else sentKernel s.external ch.socket peer q n
    let finalTask := {task with phase := Task.Phase.blocked entry (.socket (.vsock (.send it)))}
    u.external = base.setTask pid1 finalTask →
      CreditBlock u c ch f ((monAt installed h).sentBytes+n) ∧ PacketKernelUpdate s u := by
  intro n it base finalTask state
  obtain ⟨t,en,it',look,phase,fileId,offset,length,bufs⟩ := p.iterator
  cases Option.some.inj (look.symm.trans found)
  cases phase.symm.trans blocked
  have frame : base = {s.external with sockets := base.sockets} := by dsimp only [base]; split <;> rfl
  have kernel : PacketKernelUpdate s u := by
    refine ⟨task,finalTask.phase,s.external.current,base.sockets,found,rfl,?_⟩
    rw [state]; exact congrArg (fun k : KernelData => k.setTask pid1 finalTask) frame
  have nrArgs : (Engine.syscallNumber entry.context).toNat = 1 ∧ Engine.syscallArguments entry.context = c.args := by
    simp [Edge.call,found,blocked] at call
    subst c
    exact ⟨write,rfl⟩
  have cut : CreditBlock u c ch f ((monAt installed h).sentBytes+n) := by
    constructor
    · rw [state]; dsimp only [base]; split <;> exact off
    · refine ⟨finalTask,entry,it,?_,rfl,nrArgs.1,nrArgs.2,?_,?_,?_,?_⟩
      · rw [state]; simp [task?_setTask]
      · dsimp only [it]; split <;> exact fileId
      · dsimp only [it]
        split
        · rename_i zero
          simpa only [zero,Nat.add_zero] using offset
        · exact congrArg (· + n) offset
      · dsimp only [it]
        split
        · exact length
        · change iter.completed + n + (iter.remaining - n) = f.encode.size
          omega
      · have used : iter.completed < f.encode.size := by omega
        have room : n < f.encode.size - iter.completed := by omega
        have more : iter.completed+n < f.encode.size := by omega
        dsimp only [it]; split
        · exact bufs
        · simp only [advance,bufs,Files.advanceBuffers,ite_eq_left used,ite_eq_left room,ite_eq_left more]
          simp only [Nat.add_assoc,Nat.sub_sub]
    · obtain ⟨prior,_,sid,remote⟩ := p.fd.2.2
      obtain ⟨file,opened,target⟩ := conn.file
      have loc := credit_peer sid remote conn.socket conn.connection target n
      refine ⟨file,?_,?_,?_⟩
      · rw [state,← fileId]; dsimp only [base]; split <;> exact opened
      · change (match file.target with | .socket id => some id | _ => none) = _
        rw [target]
      · simp only [LinuxLemmas.peer_eq] at loc ⊢
        change (do
          let a ← u.external.socketForTarget? file.target
          let .connected r _ ← a.vsockState? | none
          return (r.cid.toNat,r.port.toNat)) = _
        rw [state]
        exact loc
  exact ⟨cut,kernel⟩

end ProvableZdr.Gate.Contracts.Wire
