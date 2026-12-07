import LinuxUser.Nsm
import LinuxUserProofs.VM.KvmRelease

namespace ProvableZdr.Gate.Contracts.Wire
open LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- Resolve the measured ioctl descriptor before inspecting its packet. The Linux
handler runs the NSM driver on the same context, including all refusal paths. -/
theorem attestation_dispatch_body {k : KernelData} {args : RawArguments} {answers cpu table minor}
    (fd : Files.DescriptorContext k table) (lookup : k.currentFileTable? = some table)
    (descriptor : fd.descriptor = (args.arg1.setWidth 32).toNat)
    (target : fd.openFile.target = .driver (.nsm minor))
    (opened : fd.openFile.hasFlag Files.OpenFlags.O_PATH = false)
    (command : args.arg2.setWidth 32 = 0xc0200a00) :
    let ctx : Context := ⟨k,answers,[],some [],cpu⟩
    (Ioctl.execute (Ioctl.Arguments.decode args)).run ctx =
      (Prod.map Outcome.returns id <$> (Nsm.ioctl Nsm.NSM_IOCTL_RAW args.arg3).run ctx) := by
  let ctx : Context := ⟨k,answers,[],some [],cpu⟩
  have resolved : (Files.descriptorContext? k table (args.arg1.setWidth 32).toNat).run ctx =
      .ok (some fd, ctx) := by
    cases fd with
    | mk number entry file present found =>
      simp only at descriptor
      subst number
      unfold Files.descriptorContext?
      split
      · rename_i missing
        rw [present] at missing
        contradiction
      · rename_i gotEntry he
        obtain rfl := Option.some.inj (he.symm.trans present)
        split
        · rename_i missing
          rw [found] at missing
          contradiction
        · rename_i gotFile hf
          obtain rfl := Option.some.inj (hf.symm.trans found)
          rfl
  have tab : getFileTable.run ctx = .ok (table, ctx) := by
    simp [getFileTable, StateT.run_bind, ctx, lookup]; rfl
  have okBind {α β : Type} (x : α) (f : α → Except Stop β) : (Except.ok x >>= f) = f x := rfl
  change (Ioctl.execute (Ioctl.Arguments.decode args)).run ctx = _
  simp only [Ioctl.execute, Ioctl.Arguments.decode, StateT.run_bind, StateT.run_get, pure_bind, tab, okBind]
  rw [resolved, okBind]
  simp only [command, opened, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    Files.FileOperations.ioctl, target, DriverFile.ioctl, StateT.run_map]
  rfl

/-- Syscall 16 resolves the live NSM descriptor and executes the raw driver
inside the stack-growth and driver-release wrappers. -/
theorem attestation_dispatch {k final : KernelData} {args : RawArguments} {answers cpu value table minor}
    (fd : Files.DescriptorContext k table)
    (lookup : k.currentFileTable? = some table)
    (descriptor : fd.descriptor = (args.arg1.setWidth 32).toNat)
    (target : fd.openFile.target = .driver (.nsm minor))
    (opened : fd.openFile.hasFlag Files.OpenFlags.O_PATH = false)
    (command : args.arg2.setWidth 32 = 0xc0200a00)
    (driver : (Nsm.ioctl Nsm.NSM_IOCTL_RAW args.arg3).run ⟨k,answers,[],some [],cpu⟩ =
      .ok (value, ⟨final,[],[],some [],cpu⟩))
    (kvm : VM.NoKvm final) (task : final.currentTask?.isSome = true) :
    Syscalls.execute k 16 args answers cpu = .ok {outcome := .returns value, kernel := final} := by
  change runOutcome k answers (withDriverReleaseOnReturn
    (growingStacks (Ioctl.execute (Ioctl.Arguments.decode args)))) cpu = _
  refine VM.runOutcome_growing_release_returns (cpu' := cpu) (growths := some []) k final answers _ value ?_ kvm.allKvmReferenced task
  rw [attestation_dispatch_body fd lookup descriptor target opened command,driver]
  rfl

end ProvableZdr.Gate.Contracts.Wire
