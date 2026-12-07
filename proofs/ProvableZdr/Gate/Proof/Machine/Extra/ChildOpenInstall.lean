import ProvableZdr.Gate.Proof.Machine.Pid1Install
import ProvableZdr.Gate.Proof.Machine.ExtraDefs

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- An occupied standard stream cannot be the reserved lowest-free descriptor. -/
theorem open_fd_bound {s tid table limit fd} (stdio : EngineStdio s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (engine : childExecutable s tid = some 4) (number : Engine.syscallNumber call.entry.context = 2)
    (tab : s.external.fileTable? call.task.fileTable = some table) (low : table.LowestFree limit 0 fd) :
    3 ≤ fd := by
  apply Nat.le_of_not_lt
  intro small
  obtain ⟨file, held⟩ := stdio tid child engine call number fd (List.mem_range.mpr small)
  obtain ⟨_, found, _⟩ := pendingSyscall_lookup call
  simp only [descriptorFile?, found, Option.bind_eq_bind, Option.bind_some, tab, Option.bind_eq_some_iff] at held
  obtain ⟨e, slot, _⟩ := held
  have taken : table.occupied fd = true := by rw [FileTable.occupied, slot]; rfl
  exact Bool.noConfusion (taken.symm.trans (lowestFree_spec low).1)

private theorem install_source {k : KernelData} {owner fd file flag id table n e f}
    (tab : (k.installOpenFile owner fd file flag).fileTable? id = some table)
    (slot : table.descriptors.get? n = some e)
    (opened : (k.installOpenFile owner fd file flag).openFiles.openFiles.get? e.openFileId = some f) :
    (∃ old, k.fileTable? id = some old ∧ old.descriptors.get? n = some e ∧
      k.openFiles.openFiles.get? e.openFileId = some f) ∨
      (id = owner ∧ n = fd ∧ f = file) := by
  have prior {old} (before : k.fileTable? id = some old) (had : old.descriptors.get? n = some e) :
      k.openFiles.openFiles.get? e.openFileId = some f := by
    simpa only [openFiles_installOpenFile, ite_eq_right (VM.descriptor_ne_freshOpenFile before had)] using opened
  change (k.modifyFileTable owner (·.insert fd ⟨k.freshOpenFile, flag⟩)).fileTable? id = some table at tab
  rw [fileTable?_modifyFileTable] at tab
  split at tab
  · rename_i same
    subst id
    obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp tab
    rw [descriptors_insert] at slot
    split at slot
    · rename_i here
      cases slot
      change (k.installOpenFile owner fd file flag).openFiles.openFiles.get? k.freshOpenFile = some f at opened
      rw [openFiles_installOpenFile, ite_eq_left rfl] at opened
      exact .inr ⟨rfl, here, (Option.some.inj opened).symm⟩
    · exact .inl ⟨old, was, slot, prior was slot⟩
  · exact .inl ⟨table, tab, slot, prior tab slot⟩

/-- An engine open installs its measured file in the caller’s table. The reserved slot receives the
classified file, and lookups at other slots resolve as before. -/
theorem engine_installed {s : KernelState} {k : KernelData} {tid task fd file flag}
    (fields : Fields s k) (child : tid ≠ pid1) (found : k.task? tid = some task)
    (engine : childExecutable {s with external := k} tid = some 4)
    (only : ∀ id t, k.task? id = some t → id = tid ∨ id = pid1)
    (allowed : ChildEngineFile fd file) :
    Fields s (k.installOpenFile task.fileTable fd file flag) := by
  have ready : ReadyKept k (k.installOpenFile task.fileTable fd file flag) := ReadyKept.same
  refine ⟨Installs.gate_of_same (s := {s with external := k}) fields.gate rfl rfl rfl,
    ⟨?_, ?_, ?_, fields.fds.own⟩, fields.rseq, ready fields.ready⟩
  · intro init tbl n e atInit tab slot live
    obtain ⟨f, opened⟩ := Option.isSome_iff_exists.mp live
    rcases install_source tab slot opened with ⟨old, before, had, got⟩ | ⟨same, _⟩
    · exact fields.fds.parent init old n e atInit before had (Option.isSome_of_eq_some got)
    · exact (fields.fds.own tid task init child found atInit same.symm).elim
  · intro id t tbl n e f off atTask gate tab slot opened
    rcases install_source tab slot opened with ⟨old, before, had, got⟩ | installed
    · exact fields.fds.gate id t old n e f off atTask gate before had got
    · obtain rfl := (only id t atTask).resolve_right off
      exact (gate engine).elim
  · intro id n f off image held
    simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at held
    obtain ⟨t, atTask, tbl, tab, e, slot, opened⟩ := held
    rcases install_source tab slot opened with ⟨old, before, had, got⟩ | ⟨_, rfl, rfl⟩
    · apply fields.fds.engine id n f off image
      simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff]
      exact ⟨t, atTask, old, before, e, had, got⟩
    · exact allowed

end ProvableZdr.Gate.Proof.Extra.ChildTrack
