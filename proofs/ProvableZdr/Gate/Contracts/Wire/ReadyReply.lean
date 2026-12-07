import ProvableZdr.Gate.Contracts.Wire.ReadyDispatch
import ProvableZdr.Gate.Contracts.Cleanup.PauseEdge

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- The descriptor and writable open description used by syscall 1. -/
def WritableSocket (k : KernelData) (args : RawArguments) (id : SocketId) : Prop :=
  ∃ table entry file, k.currentFileTable? = some table ∧
    table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry ∧
    k.openFiles.openFiles.get? entry.openFileId = some file ∧ file.target = .socket id ∧
    file.writable?.isSome = true

def sentKernel (k : KernelData) (id : SocketId) (peer : Socket.VsockAddress) (q : Socket.VsockStream)
    (count : Nat) : KernelData :=
  k.modifySocket id fun sk => {sk with protocolState := .vsock (.connected peer {q with sendSpace := q.sendSpace - count})}

abbrev readyAnswers : List Answer := [.value 0, .ok]

/-- A socket-table update retains the saved syscall entry, signal state and
return PC. An accepted reply restores the register and carries the events. -/
theorem socket_returning_reply {h s w} (inv : Invariant installed h s w)
    {caller : KernelData.PendingSyscall s.external pid1} {answers value events} {final : KernelData}
    (pending : s.external.pendingSyscall? pid1 = some caller)
    (run : Syscalls.execute s.external (Engine.syscallNumber caller.entry.context)
      (Engine.syscallArguments caller.entry.context) answers (Engine.cpuInfo P) = .ok ⟨.returns value,final,events⟩)
    (sockets : final = {s.external with sockets := final.sockets}) (refresh : caller.task.rseqNotify = false) :
    ReturningHandler s caller.entry.returnPoint.rip value events (.reply answers) ∧
    ∀ u es, Engine.step P s (.reply answers) = .next u es → PacketKernelUpdate s u := by
  have task : s.external.task? pid1 = some caller.task := Option.get_mem caller.present
  have kept : final.tasks = s.external.tasks := by rw [sockets]
  have same : ∀ t, final.task? pid1 = some t → t = caller.task := by
    intro t found
    change s.external.tasks.get? pid1 = some caller.task at task
    simpa only [KernelData.task?,kept,task,Option.some.injEq,eq_comm] using found
  have quiet : ∀ t, final.task? pid1 = some t → t.signalPending = false ∧ t.rseqNotify = false := by
    intro t found
    obtain rfl := same t found
    exact ⟨inv.endpoint.pid1Quiet.not_pending task,refresh⟩
  have saved (c : KernelData.PendingSyscall final pid1) : c.entry = caller.entry := by
    have eq := same c.task (Option.get_mem c.present)
    have phase := Cleanup.phase_of_pending c
    rw [eq,Cleanup.phase_of_pending caller] at phase
    exact (Task.Phase.syscall.inj phase).symm
  have allow := inv.endpoint.pid1Process.seccomp caller
  exact ⟨.reply pending allow run rfl quiet (fun c => by rw [saved c]) rfl,
    fun _ _ step => packet_update_of_reply pending allow run rfl sockets quiet step⟩

end ProvableZdr.Gate.Contracts.Wire
