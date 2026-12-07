import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrack
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Resume

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra ChildTrack KernelFrame

/-- PID 1 may retire a PID-specific wait when it reaps. The child's pause or
one-byte pipe wait keeps both its original entry and its descriptor slot. -/
theorem blockedAt_parent_resume {s u : KernelState} {tid p answers es} (mi : MachineInv s)
    (other : tid ≠ pid1) (old : childExecutable s tid ≠ some 4 → BlockedAt s tid p)
    (step : Engine.step P s (.resume pid1 answers) = .next u es)
    (gate : childExecutable u tid ≠ some 4) : BlockedAt u tid p := by
  have frame := KernelFrame.resume mi step
  obtain ⟨_, _, _, _, _, _, _, _, _, history, _, _⟩ := frame.trace
  intro task entry wait row blocked
  obtain ⟨prev, was, kept⟩ := history.others tid task other row
  have image := childExecutable_of_task (s := s) (u := u) history.exe row was kept.1
  obtain ⟨priorWait, ⟨prior, found, phase⟩, change⟩ := frame.passive.waits tid entry wait other ⟨task, row, blocked⟩
  cases Option.some.inj (was.symm.trans found)
  have before := old (fun engine => gate (image.trans engine)) _ _ _ was phase
  cases change with
  | same =>
    simpa only [descriptorId, row, was, Option.bind_eq_bind, Option.bind_some, kept.2.1,
      KernelData.fileTable?, frame.passive.tables] using before
  | reaped => rcases before with ⟨_, _, bad⟩ | ⟨_, _, _, _, bad⟩ <;> cases bad

/-- A pipe held by an unchanged slot remains open through the retry and its
release of wait-held descriptions. Its pipe identity and status are preserved. -/
private theorem heldPipe {k u : KernelData} {tab table fd entry file pipe}
    (entries : EntriesKept k u) (files : FilesKept k u)
    (before : k.fileTable? tab = some table) (slot : table.descriptors.get? fd = some entry)
    (opened : k.openFiles.openFiles.get? entry.openFileId = some file) (target : file.target = .pipe pipe) :
    ∃ after, u.openFiles.openFiles.get? entry.openFileId = some after ∧
      after.target = .pipe pipe ∧ after.status = file.status := by
  obtain ⟨_, _, _, present⟩ := entries _ _ _ ⟨table, before, slot, Option.isSome_of_eq_some opened⟩
  obtain ⟨after, hit⟩ := Option.isSome_iff_exists.mp present
  obtain ⟨prior, was, status, kept⟩ := files.opened _ after hit
  cases Option.some.inj (opened.symm.trans was)
  rw [target] at kept
  refine ⟨after, hit, ?_, status⟩
  rcases kept with eq | ⟨_, _, _, bad⟩ | ⟨_, _, _, bad⟩ | ⟨_, _, _, bad⟩
  · exact eq
  all_goals cases bad

/-- Every surviving child retains its dup table when PID 1 retries a wait. -/
theorem setupTable_parent_resume {s u : KernelState} {tid j answers es t} (mi : MachineInv s)
    (other : tid ≠ pid1) (old : SetupTable s tid j) (found : u.external.task? tid = some t)
    (step : Engine.step P s (.resume pid1 answers) = .next u es) : SetupTable u tid j := by
  obtain ⟨r, ran, rfl⟩ := Resume.resume_cases step
  obtain ⟨_, last, body, kernel⟩ := Resume.run_value ran
  obtain ⟨_, facts⟩ := mi.procs
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨_, _, _, _, rows⟩ := Fields.PeerPages.Retry.growing_descriptors mi.peerPages ready
    mi.pid1.noKvm mi.sockets (facts.waits pid1) body
  rw [← kernel] at rows
  have frame := KernelFrame.resume mi step
  obtain ⟨_, _, _, _, _, _, _, _, _, history, _, _⟩ := frame.trace
  obtain ⟨prior, was, kept⟩ := history.others tid t other found
  obtain ⟨task, table, input, output, a, b, fi, fo, source, tab, readOpen, readPipe, readMode,
      writeOpen, writePipe, writeMode, apart, bound, flags, stdin, stdout, stderr, original, fifth⟩ := old
  cases Option.some.inj (source.symm.trans was)
  obtain ⟨inFile, inHit, inTarget, inStatus⟩ :
      ∃ after, r.kernel.openFiles.openFiles.get? input = some after ∧ after.target = .pipe a ∧ after.status = fi.status := by
    by_cases started : 0 < j
    · exact heldPipe rows.entries frame.files tab (stdin started) readOpen readPipe
    · exact heldPipe rows.entries frame.files tab (original (by omega)) readOpen readPipe
  obtain ⟨outFile, outHit, outTarget, outStatus⟩ := heldPipe rows.entries frame.files tab fifth writeOpen writePipe
  refine ⟨t, table, input, output, a, b, inFile, outFile, found, ?_, inHit, inTarget, inStatus.trans readMode,
    outHit, outTarget, outStatus.trans writeMode, apart, bound, flags, stdin, stdout, stderr, original, fifth⟩
  simpa only [KernelData.fileTable?, kept.2.1, rows.passive.tables] using tab

end ProvableZdr.Gate.Proof.Sub.ChildSetup
