import ProvableZdr.Gate.Proof.Files.WriteActionHandler

namespace ProvableZdr.Gate.Proof.Files.WriteActions
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

private theorem support {k table base} (d : DescriptorContext k table) (field) :
    KernelKeeps base (transferSupport "write" d field) := by
  unfold transferSupport
  repeat' first | with_reducible apply KernelKeeps.stop | with_reducible apply KernelKeeps.ret | split

theorem checked {k table base} (d : DescriptorContext k table) (pos cnt) :
    KernelKeeps base (checkWrite "write" d pos cnt) := by
  unfold checkWrite
  repeat' first
    | with_reducible apply support
    | with_reducible apply KernelKeeps.ret
    | with_reducible apply KernelKeeps.branch
    | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
    | split

private theorem dispatch_file {pre post k table} (d : DescriptorContext k table)
    {id : FileId} (file : d.openFile.target = .file id)
    (space : AddressSpace) (buffer count : BitVec 64) (access : WriteBuffer d buffer.toNat count.toNat)
    (regular : KernelReturns pre post (Write.executeFile d space buffer count)) :
    KernelReturns pre post (FileOperations.write d space buffer count access) := by
  unfold FileOperations.write
  split <;> first | exact regular | simp_all

/-- Invert the resolved descriptor and dispatch through checkWrite. Invalid
descriptors and rejected counts use their actual negative return values. -/
theorem descriptor_kernel_result {pre post} (args : Write.Arguments) {ctx last : Context} {out}
    (unchanged : ∀ value k, pre k → post value k)
    (handle : ∀ table, ctx.kernel.currentFileTable? = some table → ∀ d : DescriptorContext ctx.kernel table,
      d.descriptor = args.descriptor.toNat → (∃ id, d.openFile.target = .file id) ∧
      ∀ space, KernelReturns pre post (Write.executeFile d space args.buffer args.count))
    (old : pre ctx.kernel) (ran : (Write.execute args).run ctx = .ok (out,last)) :
    ∃ value, out = .returns value ∧ post value last.kernel := by
  unfold Write.execute getFileTable getAddressSpace at ran
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at ran
  cases tab : ctx.kernel.currentFileTable? with
  | none => rw [tab] at ran; contradiction
  | some table =>
    rw [tab] at ran
    simp only [StateT.run_pure,pure_bind] at ran
    cases sp : ctx.kernel.currentSpace? with
    | none => rw [sp] at ran; contradiction
    | some space =>
      rw [sp] at ran
      simp only [StateT.run_pure,pure_bind] at ran
      unfold descriptorContext? at ran
      split at ran
      · simp only [StateT.run_pure,pure_bind] at ran; cases ran; exact ⟨_,rfl,unchanged _ _ old⟩
      · rename_i entry desc
        split at ran
        · simp only [StateT.run_pure,pure_bind] at ran; cases ran; exact ⟨_,rfl,unchanged _ _ old⟩
        · rename_i f opened
          let d : DescriptorContext ctx.kernel table := ⟨_,entry,f,desc,opened⟩
          obtain ⟨⟨id,target⟩,file⟩ := handle table tab d rfl
          simp only [StateT.run_pure,pure_bind] at ran
          apply (KernelReturns.before (checked d _ _) (fun result => ?_)) old ran
          cases result with
          | error => exact KernelReturns.pureResult _ (unchanged _)
          | ok valid => exact dispatch_file d target _ _ _ valid (file space)

theorem descriptor_result {pre post} (args : Write.Arguments) {ctx last : Context} {out}
    (unchanged : ∀ value k, holdsAt pre k → holdsAt (post value) k)
    (handle : ∀ table, ctx.kernel.currentFileTable? = some table → ∀ d : DescriptorContext ctx.kernel table,
      d.descriptor = args.descriptor.toNat → (∃ id, d.openFile.target = .file id) ∧
      ∀ space, Returns pre post (Write.executeFile d space args.buffer args.count))
    (old : holdsAt pre ctx.kernel) (ran : (Write.execute args).run ctx = .ok (out,last)) :
    ∃ value, out = .returns value ∧ holdsAt (post value) last.kernel :=
  descriptor_kernel_result (pre := holdsAt pre) (post := fun v => holdsAt (post v)) args unchanged handle old ran

end ProvableZdr.Gate.Proof.Files.WriteActions
