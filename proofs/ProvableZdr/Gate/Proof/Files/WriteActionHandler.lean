import ProvableZdr.Gate.Proof.Files.WriteResult

namespace ProvableZdr.Gate.Proof.Files.WriteActions
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

private theorem mapped {α β} {act : SysM α} (f : α → β) {base} (kept : KernelKeeps base act) :
    KernelKeeps base (f <$> act) := by
  intro ctx next value pre ok
  rw [StateT.run_map] at ok
  cases ran : act.run ctx with
  | error err => rw [ran] at ok; contradiction
  | ok p =>
    obtain ⟨v,mid⟩ := p
    rw [ran] at ok
    cases ok
    exact kept pre ran

local macro "write_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact KernelKeeps.getState
  | with_reducible exact KernelKeeps.answer
  | with_reducible exact KernelKeeps.peek
  | with_reducible exact KernelKeeps.peekError
  | with_reducible apply KernelKeeps.readIf
  | with_reducible exact KernelKeeps.task
  | with_reducible apply KernelKeeps.access
  | with_reducible apply KernelKeeps.size_refusal_with (by assumption)
  | with_reducible apply KernelKeeps.before_seal
  | with_reducible apply KernelKeeps.limit
  | with_reducible apply KernelKeeps.holds
  | with_reducible apply KernelKeeps.ret
  | with_reducible apply KernelKeeps.stop
  | with_reducible apply KernelKeeps.branch
  | with_reducible apply mapped
  | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
  | split)

private theorem choice {base} (call pos kernel context md regular) :
    KernelKeeps base (writeTransferChoice call pos kernel context md regular) := by
  unfold writeTransferChoice WriteError.read
  repeat' write_step

private theorem known_refusal {k context} (known : WriteKnownContext k context)
    {base : KernelData → Prop} (signal : KernelKeeps base SendSignal.sendFileSizeSignal) (call md cred)
    (strip : base (k.removeFilePrivileges context.file cred)) :
    KernelKeeps base (known.refusal? call md cred) := by
  unfold WriteKnownContext.refusal? writeRefusal?
  repeat' first
    | (apply KernelKeeps.effect; exact strip)
    | write_step

theorem device {base} (call md) : KernelKeeps base (gapOnDeviceNodeOrDevtmpfsFile call md) := by
  unfold gapOnDeviceNodeOrDevtmpfsFile deviceNodeGap
  repeat' write_step

theorem unsealed {base} (call seals) : KernelKeeps base (requireUnsealedWrite call seals) := by
  unfold requireUnsealedWrite
  repeat' write_step

/-- The O_DIRECT gap of a regular file outside tmpfs (lean-x86). -/
theorem direct {base} {k : KernelData} {table : FileTable} (call) (file : FileContext k table) :
    KernelKeeps base (gapOnDirectTransfer call file) := by
  unfold gapOnDirectTransfer
  repeat' write_step

theorem immutable {base} (call md) : KernelKeeps base (immutableRefusal? call md) := by
  unfold immutableRefusal? WriteError.read
  repeat' write_step

/-- The real handler reduces to two filesystem effects. The first covers
privilege removal on a seal refusal. The second covers each admitted write
choice at the actual descriptor and buffer count. -/
theorem file_kernel_result {k : KernelData} {table : FileTable} {base : KernelData → Prop} {post : BitVec 64 → KernelData → Prop}
    (d : DescriptorContext k table) (space : AddressSpace) (buffer count : BitVec 64)
    (signal : KernelKeeps base SendSignal.sendFileSizeSignal)
    (unchanged : ∀ v k, base k → post v k)
    (strip : ∀ file, fileContext? k d = some file → ∀ cred, base (k.removeFilePrivileges file.file cred))
    (applyWrite : ∀ ctx : Write.FileTarget.Context k table, fileContext? k d = some ctx.toFileContext →
      ctx.request = count.toNat → ∀ choice,
      let e := Write.effect k (.file ctx) choice
      post e.value e.kernel) :
    KernelReturns base post (Write.executeFile d space buffer count) := by
  unfold Write.executeFile
  split
  · rename_i f found
    repeat' ((try dsimp only) <;> first
      | (apply KernelReturns.effect; exact applyWrite _ found rfl _)
      | with_reducible apply KernelReturns.pureResult _ (unchanged _)
      | with_reducible apply KernelReturns.reject
      | with_reducible refine KernelReturns.before ?_ (fun _ => ?_)
      | (apply known_refusal _ signal; exact strip f found _)
      | with_reducible apply choice
      | with_reducible apply device
      | with_reducible apply unsealed
      | with_reducible apply direct
      | with_reducible apply immutable
      | write_step)
  · apply KernelReturns.reject

theorem file_result {k : KernelData} {table : FileTable} {base : FileProperty} {post : BitVec 64 → FileProperty}
    (d : DescriptorContext k table) (space : AddressSpace) (buffer count : BitVec 64)
    (unchanged : ∀ v k, holdsAt base k → holdsAt (post v) k)
    (strip : ∀ file, fileContext? k d = some file → ∀ cred, holdsAt base (k.removeFilePrivileges file.file cred))
    (applyWrite : ∀ ctx : Write.FileTarget.Context k table, fileContext? k d = some ctx.toFileContext →
      ctx.request = count.toNat → ∀ choice,
      let e := Write.effect k (.file ctx) choice
      holdsAt (post e.value) e.kernel) :
    Returns base post (Write.executeFile d space buffer count) :=
  file_kernel_result d space buffer count KernelKeeps.file_size_signal unchanged strip applyWrite

end ProvableZdr.Gate.Proof.Files.WriteActions
