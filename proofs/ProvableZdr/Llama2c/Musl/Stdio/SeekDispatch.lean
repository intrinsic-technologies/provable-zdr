import ProvableZdr.Llama2c.Musl.Stdio.SeekKernel
import ProvableZdr.Llama2c.Musl.Stdio.CloseEntry

namespace ProvableZdr.Llama2c.Musl.Stdio.Seek
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM

/-- The same checkpoint description remains selected when the syscall instruction
changes the current task to the pending-call phase. -/
def Description.afterPhase {k m tid} (d : Description k) (p : PhaseChanged k m tid)
    (cur : k.current = some tid) : Description m :=
  let tables := Close.phase_table p cur
  let opened : m.openFiles = k.openFiles := by have eq := congrArg KernelData.openFiles p.eq_tasks; exact eq
  let tree : m.fileSystem = k.fileSystem := by have eq := congrArg KernelData.fileSystem p.eq_tasks; exact eq
  { table := d.table, selected := tables.trans d.selected
    file := { d.file with
      openFilePresent := by rw [opened]; exact d.file.openFilePresent
      metadataPresent := by rw [tree]; exact d.file.metadataPresent }
    descriptor := d.descriptor, ordinary := d.ordinary, regular := d.regular
    tmpfs := d.tmpfs, maximum := d.maximum, size := d.size, contents := by
      change (m.fileSystem.contents.get? d.file.file).bind FileContents.size? = _
      rw [tree]; exact d.contents
    sizeBound := d.sizeBound, offsetBound := d.offsetBound }

theorem resultingMemory {k} (d : Description k) (w : BitVec 64) :
    (resulting d w).current = k.current ∧ (resulting d w).tasks = k.tasks ∧
    (resulting d w).spaces = k.spaces ∧ (resulting d w).backing = k.backing ∧
    (resulting d w).processes = k.processes ∧ (resulting d w).currentSpace? = k.currentSpace? := by
  unfold resulting
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem resultingCount {k} (d : Description k) (w : BitVec 64) : armedCount (resulting d w) = armedCount k := by
  unfold resulting
  split
  · rfl
  · apply armedCount_setOpenFileOffset _ _ _ _ d.file.openFilePresent
    simp only [isArmed, d.file.targetIsFile]

/-- All lists of answers are classified at the actual syscall dispatcher.
The empty list returns the measured position, every nonempty list is rejected as extra. -/
theorem dispatch {k} (d : Description k) (a : RawArguments) (fd : a.arg1 = 3) (off : a.arg2 = 0)
    (mode : a.arg3 = 1 ∨ a.arg3 = 2) (hk : NoKvm k) (answers : List Answer) (cpu : CpuInfo) :
    Syscalls.execute k 8 a answers cpu =
      if answers = [] then .ok ⟨.returns (BitVec.ofNat 64 (position d a.arg3)), resulting d a.arg3, []⟩
      else .error (.input .extra) := by
  let out := resulting d a.arg3
  have pureResult := seekBody (growths := none) (cpu := cpu) d a fd off mode answers
  have nk : NoKvm out := by
    dsimp only [out, resulting]
    split
    · exact hk
    · apply noKvm_setOpenFileOffset hk
      intro obj
      rw [d.file.targetIsFile]
      intro e; cases e
  have cur : k.currentTask?.isSome = true := by
    cases eq : k.currentTask? with
    | none => have sel := d.selected; simp [KernelData.currentFileTable?, eq] at sel
    | some x => rfl
  have present : out.currentTask?.isSome = true := by
    dsimp only [out, resulting]
    split <;> exact cur
  exact runOutcome_release_rest k out answers answers (Outcome.returns <$> Lseek.execute (Lseek.Arguments.decode a)) _
    (by simp only [StateT.run_map, pureResult]; rfl) nk.allKvmReferenced present

theorem position_ok {k} (d : Description k) (w : BitVec 64) :
    ¬Musl.ErrorResult (BitVec.ofNat 64 (position d w)) := by
  have bound : position d w ≤ Spec.Llama2c.maxLfsFileSize := by
    unfold position; split
    · exact d.offsetBound
    · exact d.sizeBound
  change position d w ≤ 2^63-1 at bound
  change ¬(18446744073709547520 < (position d w) % 2^64)
  omega

end ProvableZdr.Llama2c.Musl.Stdio.Seek
