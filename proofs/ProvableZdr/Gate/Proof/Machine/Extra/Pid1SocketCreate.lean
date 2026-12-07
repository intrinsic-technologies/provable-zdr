import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketInstall
import ProvableZdr.Gate.LinuxLemmas.FileTable

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files Walk Transfers

/-- A socket allocation uses the lowest free descriptor and installs the new open description in
the selected task's table (lean-x86 `Socket.Create.execute`; nothing is reserved). -/
theorem socket_body {c last : Context} {v} (args : Socket.Create.Arguments)
    (prior : Holds c.kernel) (current : c.kernel.current = some pid1)
    (ran : (Socket.Create.execute args).run c = .ok (v,last)) : Holds last.kernel := by
  rcases (privconst% ProvableZdr.Gate.Proof.Machine.Pid1Install ProvableZdr.Gate.Proof.Installs.placed)
      args ran with same | ⟨t,tab,limit,fd,id,status,sockets,caller,tabled,low,eq⟩
  · rw [same]; exact prior
  · rw [eq]
    have row : c.kernel.task? pid1 = some t := by simpa [KernelData.currentTask?,current] using caller
    have origTable : c.kernel.fileTable? t.fileTable = some tab := by
      simpa [KernelData.currentFileTable?,caller] using tabled
    apply install (k := {c.kernel with sockets := sockets}) (table := tab) _ _ prior origTable
    · exact (lowestFree_spec low).1
    · exact fun _ _ => ⟨t,row,rfl⟩

/-- Syscall 41 in the measured child call sets is impossible. On the parent
the allocation and its optional driver sweep both preserve the witnesses. -/
theorem socket {s : KernelState} {tid a r} (mi : MachineInv s) (prior : Holds s.external)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 41)
    (ran : Syscalls.execute s.external 41 (Engine.syscallArguments call.entry.context) a (Engine.cpuInfo P) = .ok r) :
    Holds r.kernel := by
  have init : tid = pid1 := by
    apply Classical.byContradiction
    intro other
    have allowed := mi.childCalls.pending_number other call
    rw [nr] at allowed
    exact absurd allowed (by decide)
  subst tid
  let args := Socket.Create.Arguments.decode (Engine.syscallArguments call.entry.context)
  obtain ⟨_,last,space,post,body,_,sweep,eq⟩ := Files.dispatch_return
    (body := fun a => Socket.Create.execute (.decode a)) rfl ran
  have clean : VM.NoKvm last.kernel := by
    apply Installs.socket_preserves VM.NoKvm _ _ args mi.pid1.noKvm body
    · intro k table fd old
      exact ⟨old.files,old.vms⟩
    · intro k owner fd sockets id status flag old
      refine ⟨?_,old.vms⟩
      intro n file hit driver
      rw [openFiles_installOpenFile] at hit
      split at hit
      · cases hit; intro bad; cases bad
      · exact old.files _ _ hit driver
  change Kvm.releaseUnheld space last = .ok ((),post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ clean.allKvmReferenced] at sweep
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  exact eq ▸ socket_body args prior call.selected body

end ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles
