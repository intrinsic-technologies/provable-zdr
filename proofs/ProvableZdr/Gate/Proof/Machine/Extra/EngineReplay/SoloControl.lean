import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloRaw
import ProvableZdr.Gate.Proof.Machine.ProcessIoctl
import LinuxUserProofs.VM.ArchPrctl

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- An ioctl on a regular file or pipe either returns a scalar without editing the kernel
or stops. This includes a descriptor lookup that returns EBADF. -/
private theorem soloIoctlBody {tid} (args : Ioctl.Arguments) {ctx last : Context} {out}
    (current : ctx.kernel.current = some tid) (files : SoloFileRows tid ctx.kernel)
    (ran : (Ioctl.execute args).run ctx = .ok (out,last)) :
    last.kernel = ctx.kernel ∧ ∃ v, out = .returns v := by
  unfold Ioctl.execute at ran
  have tail := Transfers.run_get_bind ran
  dsimp only at tail
  obtain ⟨table,c1,tableRan,tail⟩ := run_bind_ok tail
  obtain ⟨rfl,found⟩ := Transfers.run_getFileTable tableRan
  obtain ⟨d,c2,look,tail⟩ := run_bind_ok tail
  have kept := Walk.Reads.descriptor _ _ _ look
  cases d with
  | none => cases tail; exact ⟨kept,_,rfl⟩
  | some d =>
    simp only [KernelData.currentFileTable?,KernelData.currentTask?,current,Option.bind_some,
      Option.bind_eq_some_iff] at found
    obtain ⟨task,row,tableAt⟩ := found
    have target := files row tableAt d.descriptorPresent d.openFilePresent
    dsimp only at tail
    -- lean-x86: `Ioctl.execute` goes straight to `FileOperations.ioctl`, which checks
    -- `O_PATH` per target.
    unfold LinuxUser.Syscalls.Files.FileOperations.ioctl at tail
    rcases target with ⟨p,h⟩ | ⟨i,h⟩ <;> simp only [h] at tail <;>
      split at tail <;> cases tail <;> exact ⟨kept,_,rfl⟩

set_option maxHeartbeats 600000 in
theorem soloIoctl {tid k raw ans cpu r} (h : SoloRaw tid k) (files : SoloFileRows tid k) (cur : k.current = some tid)
    (ran : Syscalls.execute k 16 raw ans cpu = .ok r) : SoloRaw tid r.kernel ∧ ∃ v, r.outcome = .returns v := by
  apply Walk.dispatch_rel (handler := fun raw => growingStacks (Ioctl.execute (.decode raw)))
    (R := SoloRaw tid) (post := fun out => ∃ v, out = .returns v) rfl _ SoloRaw.quiet ran
  intro last out body
  apply KernelFrame.stack_retries (Q := fun out u => SoloRaw tid u ∧ ∃ v, out = .returns v) _ body
  intro c final value growth inner
  have base := h.quiet growth.quiet
  obtain ⟨same,result⟩ := soloIoctlBody _ (growth.quiet.current.trans cur) (files.quiet growth.quiet) inner
  exact ⟨same ▸ base,result⟩

set_option maxHeartbeats 800000 in
/-- ARCH_SET_FS changes the saved user entry, and an out-of-range base returns EPERM.
The release sweep after either result preserves the held descriptors. -/
theorem soloArch {tid k raw ans cpu r} (h : SoloRaw tid k) (call : KernelData.PendingSyscall k tid)
    (option : raw.arg1.setWidth 32 = ArchPrctl.ARCH_SET_FS)
    (ran : Syscalls.execute k 158 raw ans cpu = .ok r) : SoloRaw tid r.kernel ∧ ∃ v, r.outcome = .returns v := by
  obtain ⟨cur,row,phase⟩ := pendingSyscall_lookup call
  apply Walk.dispatch_rel
    (handler := Handler.returning fun a => growingStacks (ArchPrctl.execute (a.arg1.setWidth 32) a.arg2))
    (R := SoloRaw tid) (post := fun out => ∃ v, out = .returns v) rfl _ SoloRaw.quiet ran
  intro last out body
  unfold Handler.returning at body
  rw [StateT.run_map] at body
  dsimp only at body
  rw [option] at body
  by_cases bound : raw.arg2.toNat < Memory.Range.taskSize
  · have exactRun := VM.archPrctl_setFS_run (cpu := cpu) (growths := some []) k tid call.task call.entry raw.arg2 ans cur row phase bound
    rw [VM.growingStacks_run_ok _ _ _ _ exactRun] at body
    cases body
    exact ⟨h.setTask row _ rfl trivial rfl,_,rfl⟩
  · have scalar : (ArchPrctl.execute ArchPrctl.ARCH_SET_FS raw.arg2).run
        ⟨k,ans,[],some [],cpu⟩ = .ok (Errno.EPERM.result,⟨k,ans,[],some [],cpu⟩) := by
      simp [ArchPrctl.execute,ArchPrctl.ARCH_SET_FS,ArchPrctl.ARCH_GET_CPUID,ArchPrctl.ARCH_SET_CPUID,
        ArchPrctl.ARCH_GET_XCOMP_SUPP,ArchPrctl.ARCH_GET_XCOMP_PERM,ArchPrctl.ARCH_GET_XCOMP_GUEST_PERM,
        ArchPrctl.ARCH_REQ_XCOMP_PERM,ArchPrctl.ARCH_REQ_XCOMP_GUEST_PERM,Nat.le_of_not_gt bound]
      <;> rfl
    rw [VM.growingStacks_run_ok _ _ _ _ scalar] at body
    cases body
    exact ⟨h,_,rfl⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay
