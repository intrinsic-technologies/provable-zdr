import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DispatchReturn
import LinuxUserProofs.VM.DescriptorAccess

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

private def PipeResult (c : Context) : Except Stop (Outcome × Context) → Prop
  | .ok (_, last) => last = c
  | .error stop => ∀ sid start count rem, stop ≠ .input (.grewStack sid start count rem)

private theorem pipe_ioctl (c : Context) (args : Ioctl.Arguments)
    (pipe : ∀ t e f, c.kernel.currentFileTable? = some t → t.descriptors.get? args.descriptor.toNat = some e →
      c.kernel.openFiles.openFiles.get? e.openFileId = some f → ∃ id, f.target = .pipe id) :
    PipeResult c ((Ioctl.execute args).run c) := by
  have missing (t : FileTable) (bad : ∀ e f, t.descriptors.get? args.descriptor.toNat = some e →
      c.kernel.openFiles.openFiles.get? e.openFileId ≠ some f) :
      Syscalls.Files.descriptorContext? c.kernel t args.descriptor.toNat = pure none := by
    unfold Syscalls.Files.descriptorContext?
    split <;> first | rfl | skip
    split <;> first | rfl | exact (bad _ _ (by assumption) (by assumption)).elim
  simp only [Ioctl.execute, getFileTable, StateT.run_bind, StateT.run_get, pure_bind]
  cases table : c.kernel.currentFileTable? with
  | none => exact fun _ _ _ _ => nofun
  | some tbl =>
    simp only [StateT.run_pure, pure_bind]
    cases slot : tbl.descriptors.get? args.descriptor.toNat with
    | none => rw [missing tbl (by intro e f eq; rw [slot] at eq; cases eq)]; rfl
    | some e =>
      cases file : c.kernel.openFiles.openFiles.get? e.openFileId with
      | none =>
        rw [missing tbl (by
          intro e' f eq
          cases Option.some.inj (slot.symm.trans eq)
          rw [file]
          nofun)]
        rfl
      | some f =>
        obtain ⟨id, target⟩ := pipe _ _ _ table slot file
        rw [VM.descriptorContext_run _ _ _ _ _ _ slot file]
        simp only [pure_bind, Syscalls.Files.FileOperations.ioctl, target]
        repeat' first | rfl | exact fun _ _ _ _ => nofun | split

/-- The child's ioctl queries a pipe end. A successful dispatch leaves the whole kernel
unchanged, even when its descriptor number is absent or dangling. -/
theorem peer_ioctl_kernel {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (nr : Engine.syscallNumber call.entry.context = 16)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : r.kernel = s.external := by
  rw [nr] at ran
  apply Walk.dispatch_noKvm (R := fun k => k = s.external) (fun h => h ▸ mi.pid1.noKvm)
    (handler := fun raw => growingStacks (Ioctl.execute (.decode raw))) rfl _ ran
  intro last out wrapped
  let start : Context := {kernel := s.external, answers, cpu := Engine.cpuInfo P}
  let c := {start with failedGrowths := some []}
  let body := Ioctl.execute (Ioctl.Arguments.decode (Engine.syscallArguments call.entry.context))
  change (growingStacks body).run start = .ok (out,last) at wrapped
  have actual := pipe_ioctl c (Ioctl.Arguments.decode (Engine.syscallArguments call.entry.context)) (child_ioctl_pipe mi call nr child)
  change PipeResult c (body.run c) at actual
  cases raw : body.run c with
  | error err =>
    rw [raw] at actual
    rw [VM.growingStacks_run_error _ start err raw actual] at wrapped
    contradiction
  | ok value =>
    obtain ⟨v, mid⟩ := value
    rw [raw] at actual
    rw [VM.growingStacks_run_ok _ start mid v raw] at wrapped
    cases wrapped
    exact congrArg Context.kernel actual

end ProvableZdr.Gate.Proof.KernelFrame
