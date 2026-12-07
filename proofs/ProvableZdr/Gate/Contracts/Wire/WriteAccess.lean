import ProvableZdr.Gate.Contracts.Wire.PublicWriteFirst
import ProvableZdr.Gate.Contracts.Wire.ReadReply
import LinuxUserProofs.VM.WriteEvery

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- A session descriptor that fails the write access check consumes no
answers. An accepted packet returns EBADF with the original kernel and log. -/
theorem write_unwritable_run {k : KernelData} {raw : RawArguments} {answers cpu r table desc file sp}
    (tab : k.currentFileTable? = some table)
    (lookup : table.descriptors.get? (raw.arg1.setWidth 32).toNat = some desc)
    (opened : k.openFiles.openFiles.get? desc.openFileId = some file) (denied : file.writable? = none)
    (space : k.currentSpace? = some sp) (task : k.currentTask?.isSome = true) (noKvm : VM.NoKvm k)
    (run : Syscalls.execute k 1 raw answers cpu = .ok r) :
    answers = [] ∧ r = ⟨.returns Errno.EBADF.result,k,[]⟩ := by
  have body := VM.write_execute_run_badf (growths := some []) (cpu := cpu) k raw answers table sp tab space (by
    intro entry atFd
    cases Option.some.inj (lookup.symm.trans atFd)
    exact ⟨file,opened,denied⟩)
  have grew := VM.growingStacks_run_ok _ ⟨k,answers,[],none,cpu⟩ _ _ body
  have dispatch := VM.runOutcome_release_rest k k answers answers _ _ grew noKvm.allKvmReferenced task
  change runOutcome k answers (withDriverReleaseOnReturn (growingStacks
    (Syscalls.Files.Write.execute (Syscalls.Files.Write.Arguments.decode raw)))) cpu = .ok r at run
  rw [dispatch] at run
  split at run
  · exact ⟨by assumption,(Except.ok.inj run).symm⟩
  · contradiction

/-- Resolve the owner and saved registers of the initial write against PID 1. -/
theorem initial_write_call {s u answers es c}
    (call : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (number : c.nr = 1) :
    ∃ caller : KernelData.PendingSyscall s.external pid1, s.external.pendingSyscall? pid1 = some caller ∧
      Engine.syscallNumber caller.entry.context = 1 ∧ Engine.syscallArguments caller.entry.context = c.args := by
  rw [← pid]
  obtain ⟨caller,ref,nr,args,_⟩ := Attempt.call_reply rfl call
  exact ⟨caller,ref,BitVec.toNat_inj.mp (nr.symm.trans number),args.symm⟩

set_option maxHeartbeats 800000 in
/-- This initial-reply case applies to each writing site. The machine
invariant supplies the caller's rseq condition, including for errors. -/
theorem first_write_unwritable {h s w answers u es c pre issued old ch f next b j}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (pending : PendingSend installed h ⟨s,.reply answers,u,es⟩ c w pre issued old ch f next b j)
    (path : ReadyWritePath h pre issued) (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (number : c.nr = 1)
    (denied : ∀ file, (Edge.mk s (.reply answers) u es).callFile c = some file → file.writable? = none) :
    WriteOutcome h pre issued ⟨s,.reply answers,u,es⟩ c ch f := by
  obtain ⟨caller,ref,nr,args⟩ := initial_write_call call pid number
  obtain ⟨table,desc,file,_,_,_,tab,lookup,_,opened,seen,_⟩ := initial_session_socket pending.fd pid caller.selected
  have found : s.external.task? pid1 = some caller.task := Option.get_mem caller.present
  have selected : s.external.currentTask? = some caller.task := by simp [KernelData.currentTask?,caller.selected,found]
  obtain ⟨_,_,_,sp,_,space,_⟩ := inv.endpoint.refined.machine.images.source
  have active : s.external.currentSpace? = some sp := by
    simp [KernelData.currentSpace?,selected,inv.endpoint.refined.machine.images.taskSpace caller.task found,space]
  obtain ⟨r,executed,_⟩ := Attempt.reply_exec ref (mi.seccomp pid1 caller.task found) step
  have run := executed
  rw [nr,args] at run
  have ⟨_,result⟩ := write_unwritable_run (r := r) tab lookup opened (denied file seen) active
    (by simp [selected]) inv.endpoint.noKvm run
  rw [result] at executed
  obtain ⟨_,procs⟩ := mi.procs
  have history : WriteReturnHistory h pre issued ⟨s,.reply answers,u,es⟩ Errno.EBADF.result [] :=
    .reply rfl path ref executed rfl (mi.childCalls.refresh procs.tasks found)
  apply WriteOutcome.error history
  exact Int.lt_of_lt_of_le (by decide : Errno.EBADF.result.toInt < 0) (Int.natCast_nonneg _)

end ProvableZdr.Gate.Contracts.Wire
