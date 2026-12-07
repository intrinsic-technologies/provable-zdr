import ProvableZdr.Llama2c.Musl.Stdio.Inv
import ProvableZdr.Linux.LoaderState

/-! The inherited descriptions and the initial canonical queue of the runq session. -/
namespace ProvableZdr.Llama2c.Musl.Stdio

open LinuxUser LinuxUserPrelude ProvableZdr.Spec ProvableZdr.Spec.Llama2c

variable {elf : Prelude.Bytes.Chunked} {state : KernelState} {tid : Tid}
  {launch : Loader.Launch} {input : Loader.Input} {body sys user : List UInt8}
  {pty : TtyId} {ckpt tok : FileId}

/-- All three retained descriptors name the same description in the live kernel tables. -/
theorem launch_descriptors (h : L2LaunchFor elf state tid launch input body sys user pty ckpt tok) :
    ∃ f, f.target = .tty pty ∧ f.status.toNat % 4 = 2 ∧
      f.hasFlag Syscalls.Files.OpenFlags.O_NONBLOCK = false ∧
      ∀ fd ∈ standardDescriptors, ∃ table entry,
        state.external.currentFileTable? = some table ∧ table.descriptors.get? fd = some entry ∧
        state.external.openFiles.openFiles.get? entry.openFileId = some f := by
  obtain ⟨f, shared⟩ := h.oneDescription
  have stdinFile := shared 0 (by decide)
  obtain ⟨mode, blocking, -⟩ := h.rdwr f stdinFile
  obtain ⟨g, hg, target, -⟩ := Linux.keptTty?_some (h.std 0 (by decide))
  have same : g = f := Option.some.inj (hg.symm.trans stdinFile)
  subst g
  obtain ⟨prog, choice, -, -, loaded⟩ := h.loaded
  obtain ⟨interpreter, built⟩ := LinuxUserProofs.VM.load_eq_build prog input launch choice tid loaded
  rw [built]
  -- The descriptor table `build` installs does not depend on the interpreter.
  have table : (Loader.build Machine.Profile.platform prog input launch choice tid
      interpreter).external.currentFileTable? = some (Loader.closeOnExec launch.inherited).1 := by
    simp [Loader.build, Machine.ThreadContext.installUser, Machine.ThreadContext.install,
      Machine.initialState, KernelData.setTask, KernelData.currentFileTable?, KernelData.currentTask?,
      KernelData.task?, KernelData.fileTable?]
    rfl
  refine ⟨f, target, mode, blocking, fun fd member => ?_⟩
  obtain ⟨entry, inTable, inFiles⟩ := Linux.keptFile?_some (shared fd member)
  exact ⟨_, entry, table, inTable, inFiles⟩

theorem launch_staticFds (h : L2LaunchFor elf state tid launch input body sys user pty ckpt tok) :
    ∀ fd ∈ standardDescriptors, DescriptorIs state.external fd (.tty pty) := by
  obtain ⟨f, target, _, _, descriptors⟩ := launch_descriptors h
  intro fd member
  obtain ⟨table, entry, ht, he, hf⟩ := descriptors fd member
  exact ⟨table, entry, f, ht, he, hf, target⟩

theorem launch_queue (h : L2LaunchFor elf state tid launch input body sys user pty ckpt tok) :
    ∃ tail tty, state.external.tty? pty = some tty ∧ tty.canonical = true ∧
      tty.remainingInput = InputPhase.queue sys user tail (.system 0) := by
  obtain ⟨tail, ht⟩ := h.input
  obtain ⟨tty, found, queue⟩ := Option.map_eq_some_iff.mp ht
  have canonical := h.canonical
  rw [found] at canonical
  refine ⟨tail, tty, found, Option.some.inj canonical, ?_⟩
  simpa [InputPhase.queue, gatewayPrefix, List.append_assoc] using queue

/-- O_RDWR supplies both access modes once O_PATH is ruled out. -/
theorem ordinary_access_iff {f : OpenFile} (h : f.status.toNat % 4 = 2) :
    (f.Readable ∧ f.Writable) ↔ f.hasFlag Syscalls.Files.OpenFlags.O_PATH = false := by
  exact ⟨fun a => a.1.1, fun flag => ⟨⟨flag, Or.inr h⟩, ⟨flag, Or.inr h⟩⟩⟩

theorem deployed_access (parent : Nat) (body sys user : List UInt8) (fd : Nat)
    (member : fd ∈ standardDescriptors) :
    keptFile? (deployLaunchL2 parent body sys user) fd = some deployTtyFile ∧
      deployTtyFile.Readable ∧ deployTtyFile.Writable := by
  have cases : fd = 0 ∨ fd = 1 ∨ fd = 2 := by simpa [standardDescriptors, STDIN_FILENO, STDOUT_FILENO, STDERR_FILENO] using member
  refine ⟨?_, by decide, by decide⟩
  change keptFile? (deployLaunchL2 0 [] [] []) fd = some deployTtyFile
  rcases cases with rfl | rfl | rfl <;> decide +kernel

end ProvableZdr.Llama2c.Musl.Stdio
