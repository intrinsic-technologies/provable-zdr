import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentBuffers
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame

private theorem nsm_action {base : KernelData} (command addr : BitVec 64) :
    ParentAction (ParentState base) (Nsm.ioctl command addr) := by
  have record (request) : ParentAction (ParentState base)
      (modifyKernel fun k => {k with drivers.nsmRequests := k.drivers.nsmRequests.push request}) :=
    ParentAction.changed _ (fun _ h => h.tables)
  unfold Nsm.ioctl
  repeat' first
    | with_reducible apply ParentState.read
    | with_reducible apply ParentState.write
    | with_reducible apply record
    | with_reducible apply ParentAction.branch
    | (unfold Nsm.Choice.read)
    | parent_buffer

/-- A growth packet from a measured ioctl comes from a copy in the NSM
command. Descriptor lookup and pipe responses cannot emit that packet. -/
private theorem ioctl_growth {base} {c : Context} {id start count rem} (args : Ioctl.Arguments) (h : ParentState base c.kernel)
    (site : Transfers.IoctlSite args.descriptor.toNat c.kernel)
    (failure : (Ioctl.execute args).run c = .error (.input (.grewStack id start count rem))) : id = 0 := by
  unfold Ioctl.execute at failure
  have failure := (privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers
    ProvableZdr.Gate.Proof.PrefixTransfers.run_get_bind_error) failure
  dsimp only at failure
  rcases KWalk.run_bind_error failure with first | ⟨table,c1,r1,rest⟩
  · unfold getFileTable at first
    simp only [StateT.run_bind,StateT.run_get,pure_bind] at first
    split at first <;> cases first
  obtain ⟨rfl,atTable⟩ := Transfers.run_getFileTable r1
  rcases KWalk.run_bind_error rest with first | ⟨d,c2,r2,rest⟩
  · unfold LinuxUser.Syscalls.Files.descriptorContext? at first
    repeat' first | cases first | split at first
  have eq := Walk.Reads.descriptor _ _ _ r2
  cases d with
  | none => cases rest
  | some d =>
    have num := Transfers.run_descriptorContext r2
    have kind := site table d.entry d.openFile atTable (num ▸ d.descriptorPresent) d.openFilePresent
    dsimp only at rest
    unfold LinuxUser.Syscalls.Files.FileOperations.ioctl at rest
    rcases kind with ⟨node,target⟩ | ⟨pipe,target⟩
    · simp only [target] at rest
      split at rest
      · cases rest
      unfold DriverFile.ioctl at rest
      rw [StateT.run_map] at rest
      cases raw : (Nsm.ioctl (args.request.setWidth 64) args.argument).run c2 with
      | ok p => rw [raw] at rest; cases rest
      | error err =>
        rw [raw] at rest
        cases rest
        exact (nsm_action _ _).grew (eq ▸ h) raw
    · simp only [target] at rest
      split at rest <;> cases rest

theorem parent_ioctl_handler {s : KernelState} {answers r} (mi : MachineInv s) (pk : ParentBssValid s.external)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 16)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ParentMemory s.external r.kernel := by
  let args := Ioctl.Arguments.decode (Engine.syscallArguments call.entry.context)
  let S (k : KernelData) := ParentState s.external k ∧ Transfers.IoctlSite args.descriptor.toNat k
  have begin_ : S s.external := ⟨ParentState.start mi pk (pendingSyscall_lookup call).1,KernelFrame.ioctlSite mi call nr⟩
  rw [nr] at ran
  suffices post : ParentState s.external r.kernel from post.memory
  apply Walk.dispatch_noKvm (fun x : ParentState s.external _ => x.free)
    (handler := fun a => growingStacks (Ioctl.execute (.decode a))) rfl _ ran
  intro last out body
  apply stack_retries_with (S := S) (Q := fun _ k => ParentState s.external k) begin_ _ _ body
  · rintro c id a n rem stack ⟨h,site⟩ fail upper
    cases ioctl_growth args h site fail
    exact ⟨h.grow upper,site.grow _ _ _ _ _⟩
  · rintro c next val ⟨h,site⟩ actual
    obtain ⟨_,_,same | ⟨ctx,was,raw⟩⟩ := Transfers.ioctl_result args site actual
    · exact same ▸ h
    · exact (nsm_action _ _).ok (was ▸ h) raw

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
