import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.ConnectReady
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.ConnectPacket
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.Connect

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Syscalls.Socket Boot Boot.K2c

theorem connectStopped_of_ledger
    (ledger : ∀ {h s w}, Invariant installed h s w → SourceFacts h s → BootLedger h s) : Stopped 42 := by
  apply connectStopped_of_handler
  intro h s w tid answers inv src call _ turn nr
  obtain rfl : tid = pid1 := pid1_of_reply_number src.machine turn call.selected call (by rw [nr]; decide)
  obtain ⟨cur,row,phase⟩ := pendingSyscall_lookup call
  obtain ⟨only,fd,id,port,sockFd,fresh,rdi,rdx,part⟩ := connectReady (ledger inv src) inv src call nr
  obtain ⟨sock,lookup,proto⟩ := fresh
  let args := Connect.Arguments.decode (Engine.syscallArguments call.entry.context)
  let ctx : Context := {kernel := s.external, answers, cpu := Engine.cpuInfo P}
  let c : Context := {ctx with failedGrowths := some []}
  have quiet := src.machine.pid1.pid1Quiet.not_pending row
  have caller : c.kernel.currentTask? = some call.task := by
    change s.external.currentTask? = some call.task
    simp [KernelData.currentTask?,cur,row]
  obtain ⟨sp,space⟩ := sockaddr_space row part
  have mapped := sockaddr_mapped row space part
  have len : args.length = 16 := by
    apply BitVec.eq_of_toNat_eq
    simp only [args,Connect.Arguments.decode,Engine.syscallArguments, BitVec.toNat_setWidth,rdx]
    rfl
  have fdEq : args.fd.toNat = fd := by
    have small : fd < 8 := by
      refine Nat.lt_of_not_le fun big => ?_
      have no := src.machine.fds.1.2.2.2.2.2.2.2.2 fd big
      simp [SockFd,no] at sockFd
    simp only [args,Connect.Arguments.decode,Engine.syscallArguments,BitVec.toNat_setWidth,rdi]
    omega
  have «ends» := connect_exec_end (ctx := c) (args := args) cur row phase quiet space len mapped src.machine.sockets rfl
  change SafeHandlerResult ((growingStacks (Connect.execute args)).run ctx)
  cases raw : (Connect.execute args).run c with
  | error why =>
    rw [VM.growingStacks_run_error _ _ _ raw («ends».1 _ raw)]
    have getSpace : c.kernel.currentSpace? = some sp := by simp only [KernelData.currentSpace?,caller,Option.bind_some]; exact space
    obtain ⟨_,facts⟩ := src.machine.procs
    obtain ⟨_,_,⟨tab,table⟩,_⟩ := KernelFrame.task_resources facts.tasks row
      (by simp [Task.holdsResources,Task.exitWork,phase])
    have tabHere : c.kernel.currentFileTable? = some tab := by
      simp only [KernelData.currentFileTable?,caller,Option.bind_some]; exact table
    apply connectPacketQuiet cur row phase quiet ⟨tab,tabHere⟩ (noConnectWait_of_onlyTask only call)
      len space mapped _ _ raw
    · intro e failed
      have ready := (AttemptRead.userBytes (ParentRegions.of_growth src .refl) caller
        (inv.endpoint.refined.machine.images.taskSpace _ row) getSpace args.address 16) c rfl (by intro e; cases e)
      rw [failed] at ready
      exact ready.quiet
    · intro table d opened ht hd ho
      have df : descriptorFile? s pid1 fd = some opened := by
        change s.external.currentFileTable? = some table at ht
        simp only [KernelData.currentFileTable?,KernelData.currentTask?,cur,Option.bind_some,row] at ht
        rw [fdEq] at hd
        simp only [descriptorFile?,row,Option.bind_eq_bind,Option.bind_some]
        change (s.external.fileTable? call.task.fileTable).bind _ = _
        rw [ht]; simp only [Option.bind_some,hd]; exact ho
      refine ⟨id,sock,?_,lookup,proto⟩
      cases tag : opened.target <;> simp [SockFd,df,installed,vsockAPI,tag] at sockFd
      exact congrArg _ sockFd
  | ok pair =>
    obtain ⟨out,last⟩ := pair
    rw [VM.growingStacks_run_ok _ _ _ _ raw]
    cases «ends».2 _ _ raw with
    | early e c' kernel _ =>
      exact ⟨call.task, kernel ▸ caller, kernel ▸ src.machine.pid1.noKvm⟩
    | vsock file opened id' bytes c0 desc target read k0 e0 fin =>
      cases fin with
      | waits => trivial
      | sent => trivial
      | returns e last sockets sent kernel _ _ =>
        change ∃ t, last.kernel.currentTask? = some t ∧ VM.NoKvm last.kernel
        rw [kernel,k0]
        exact ⟨call.task,caller,src.machine.pid1.noKvm.files,src.machine.pid1.noKvm.vms⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
