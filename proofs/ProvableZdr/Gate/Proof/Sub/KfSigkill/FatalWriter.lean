import ProvableZdr.Gate.Proof.Machine.Extra.ChildWriteDescriptor
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalHandlers
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrack

/-! # The pre-exec child writes only to a status pipe with a reader (`ChildWriteReader`)

A resumable pre-exec child is in a setup or reporter phase of its incarnation (`ChildTrack.Holds`:
the engine phase has executable 4, the exit phases no resume, the retired phase no task). There
`SetupRow` names the status pipe's write end at `p.statusFd`, and `BlockedAt` puts a blocked pipe
write on that descriptor. Two facts are not in `SourceFacts` and are named premises:

* `ChildWriteFd`: a pending child `write` names `p.statusFd`;
* `StatusReader`: the status pipe has a reader while the child can resume before its
  exec.

From them, both clauses of `ChildWriteReader` follow. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs

/-- The open description behind a descriptor's identity and file. -/
theorem openFile_of_descriptor {s : KernelState} {tid : Tid} {fd : Nat} {id : OpenFileId}
    {file : OpenFile} (named : descriptorId s tid fd = some id)
    (opened : descriptorFile? s tid fd = some file) :
    s.external.openFiles.openFiles.get? id = some file := by
  unfold descriptorId at named
  unfold descriptorFile? at opened
  simp only [Std.TreeMap.get?_eq_getElem?] at named opened ⊢
  cases task : s.external.task? tid with
  | none => simp [task] at named
  | some t =>
    cases table : s.external.fileTable? t.fileTable with
    | none => simp [task, table] at named
    | some tb =>
      cases entry : tb.descriptors[fd]? with
      | none => simp [task, table, entry] at named
      | some en =>
        simp [task, table, entry] at named opened
        rw [← named]
        exact opened

/-- The incarnation supplies continuity of the outstanding child from this fork.
A status reader only has to survive that interval. -/
theorem childWriteReader_of_live (writeFd : ChildWriteFd)
    (reader : ∀ {h s w tid}, Invariant installed h s w → SourceFacts h s → tid ≠ pid1 →
      childExecutable s tid ≠ some 4 → ∀ {pre f tail p ph}, h = pre ++ f :: tail →
      Extra.ChildTrack.Birth pre f tid p →
      (∀ j ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take j) = some tid) →
      Extra.ChildTrack.Walk Extra.ChildTrack.rules tid p f.after tail ph s →
      (Extra.taskResume? s tid).isSome = true → s.external.pipeHasReader p.status = true) :
    ChildWriteReader := by
  intro h s w tid inv src other gate
  have domain := inv.endpoint.refined.lifetime.domain
  refine ⟨?_, ?_⟩
  · intro call nr file opened
    obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
    obtain ⟨pre, f, tail, p, ph, split, birth, live, walk⟩ :=
      Extra.ChildTrack.incarnation src.extra.childTrack domain other found
    have resumable : Extra.taskResume? s tid =
        some ⟨true, call.entry.returnPoint.rip.toNat, call.entry.context⟩ := by
      simp [Extra.taskResume?, found, phase]
    obtain ⟨j, row⟩ := setupRow_of_resumable walk gate resumable
    have status := (row _ resumable).2.2.2.2.2.1
    rw [writeFd inv src other gate split birth walk call nr, status] at opened
    cases opened
    exact ⟨p.status, rfl, reader inv src other gate split birth live walk (by rw [resumable]; rfl)⟩
  · intro task entry fid b n done file id found blocked opened target
    obtain ⟨pre, f, tail, p, ph, split, birth, live, walk⟩ :=
      Extra.ChildTrack.incarnation src.extra.childTrack domain other found
    have resumable : Extra.taskResume? s tid =
        some ⟨true, entry.returnPoint.rip.toNat, entry.context⟩ := by
      simp [Extra.taskResume?, found, blocked]
    obtain ⟨j, row⟩ := setupRow_of_resumable walk gate resumable
    have status := (row _ resumable).2.2.2.2.2.1
    rcases walk.last.1.2 gate _ _ _ found blocked with ⟨_, _, bad⟩ | ⟨_, _, sfile, named, eq⟩
    · cases bad
    · cases eq
      rw [openFile_of_descriptor named status] at opened
      cases opened
      cases target
      exact reader inv src other gate split birth live walk (by rw [resumable]; rfl)

end ProvableZdr.Gate.Proof.KfSigkill
