import ProvableZdr.Llama2c.ReadCheckpoint.Mmap.Select

namespace ProvableZdr.Llama2c.ReadCheckpoint.Mmap
open LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.Syscalls.Memory
open LinuxUserProofs.VM

/-- For the deployed arguments the two file lookups select the same ordinary
description. Only the address-or-errno reply consumes input. -/
theorem fileHandler {k t sp} (d : Source k) (task : k.currentTask? = some t)
    (space : k.currentSpace? = some sp) (ctx : Syscalls.Context) (kernel : ctx.kernel = k) :
    (Outcome.returns <$> Mmap.execute fileArgs).run ctx =
      (do let (choice, rest) ← (Mmap.Choice.read sp k.placementFloor fileArgs (.ofFile fileArgs false)).run ctx
          let eff := chosenEffect k t.space d.file.file choice
          pure (Outcome.returns eff.value, {rest with kernel := eff.kernel})) := by
  subst kernel
  have desc := descriptorContext_run ctx.kernel d.table d.file.descriptor d.file.entry d.file.openFile ctx
    d.file.descriptorPresent d.file.openFilePresent
  have fd : fileArgs.descriptor.toNat % 2^32 = d.file.descriptor := d.fd.symm
  have route : FileOperations.mmapRoute d.file.toDescriptorContext = .file d.file.file := by
    simp only [FileOperations.mmapRoute,d.file.targetIsFile]
  have src := sourceRun d ctx
  have rep : fileArgs.replaces = false := by decide
  have anon : fileArgs.hasFlag Mmap.Arguments.MAP_ANONYMOUS = false := by decide
  have sup : Mmap.supported fileArgs = false := by decide
  have gd : Mmap.growsDownSupported fileArgs = false := by decide
  have head : (Mmap.execute fileArgs).run ctx = (Mmap.executeFile fileArgs).run ctx := by
    simp only [Mmap.execute, getCurrentTask, getFileTable, StateT.run_bind, StateT.run_get,
      pure_bind, task, d.selected, rep, anon, Bool.false_and, Bool.false_eq_true, Bool.not_false,
      ↓reduceIte, StateT.run_pure, fd, desc, sup, gd]
    rw [show FileOperations.mmapRoute _ = _ from route]
  have fs : Mmap.fileSupported fileArgs = true := by decide
  have offa : (fileArgs.offset.toNat % BackingStore.pageSize != 0) = false := by decide
  have ex : fileArgs.permissions.execute = false := by decide
  rw [StateT.run_map, head]
  simp only [Mmap.executeFile, fs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, getCurrentTask,
    getAddressSpace, getFileTable, StateT.run_bind, StateT.run_get, pure_bind, task, space,
    d.selected, StateT.run_pure, offa, src, ex, Bool.and_false]
  have okBind : ∀ {α β : Type} (x : α) (f : α → Except Stop β), (Except.ok x >>= f) = f x :=
    fun _ _ => rfl
  simp only [okBind, StateT.run_bind]
  simp only [rep, d.notHugetlbfs, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    Mmap.selectFile]
  rw [d.form_eq' sp]
  simp only [StateT.run_bind]
  have sync : ∀ file, Mmap.syncRefused ctx.kernel file fileArgs = false := fun file => by
    simp only [Mmap.syncRefused, (by decide : fileArgs.hasFlag Mmap.Arguments.MAP_SYNC = false), Bool.false_and]
  have pop : Mmap.populatesCopies fileArgs = false := by decide
  cases hr : (Mmap.Choice.read sp ctx.kernel.placementFloor fileArgs (.ofFile fileArgs false)).run ctx with
  | error e => rfl
  | ok pair =>
    obtain ⟨choice, rest⟩ := pair
    simp only [okBind]
    rw [resolution d t.space choice]
    cases choice with
    | failed errno => rfl
    | failedAfterUnmap _ h => exact ((by decide : fileArgs.replaces ≠ true) h).elim
    | allocated addr =>
      simp only [sync, Bool.false_eq_true, ↓reduceIte, d.charge, Mmap.PopulatedCount.read, pop,
        Bool.not_false]
      rfl

end ProvableZdr.Llama2c.ReadCheckpoint.Mmap
