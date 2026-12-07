import ProvableZdr.Gate.TraceProofs.ChildReplyHandlers
import ProvableZdr.Gate.Proof.Machine.Child
import LinuxUserProofs.Process.RegularReadChoice
import LinuxUserProofs.VM.OpenFresh
import ProvableZdr.Gate.LinuxLemmas.FileTable

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUserProofs.EngineProjection LinuxUserProofs.VM
open scoped LinuxUserProofs.VM.FileTableOrder

private theorem descriptorFile_installed {k : KernelState} {tid : Tid} {t : Task} {table : FileTable}
    (found : k.external.task? tid = some t) (atTable : k.external.fileTable? t.fileTable = some table)
    (fd : Nat) (f : OpenFile) (n : Nat) :
    descriptorFile? {k with external := k.external.installOpenFile t.fileTable fd f false} tid n =
      if n = fd then some f else descriptorFile? k tid n := by
  have task : (k.external.installOpenFile t.fileTable fd f false).task? tid = some t := found
  have table' : (k.external.installOpenFile t.fileTable fd f false).fileTable? t.fileTable =
      some (table.insert fd ⟨k.external.freshOpenFile,false⟩) := by
    change (k.external.fileTables.modify t.fileTable (·.insert fd ⟨k.external.freshOpenFile,false⟩))[t.fileTable]? = _
    rw [Std.TreeMap.getElem?_modify_self]
    change k.external.fileTables[t.fileTable]? = some table at atTable
    rw [atTable]; rfl
  simp only [descriptorFile?, Option.bind_eq_bind, task, table', found, atTable, Option.bind_some]
  by_cases same : n = fd
  · subst same
    rw [ite_eq_left rfl]
    have entry : (table.insert n ⟨k.external.freshOpenFile,false⟩).descriptors.get? n = some ⟨k.external.freshOpenFile,false⟩ := by
      simp [FileTable.insert]
    rw [entry, Option.bind_some]
    change (k.external.openFiles.openFiles.insert k.external.freshOpenFile f).get? k.external.freshOpenFile = some f
    simp
  · rw [ite_eq_right same]
    have entry : (table.insert fd ⟨k.external.freshOpenFile,false⟩).descriptors.get? n = table.descriptors.get? n := by
      simp [FileTable.insert, Std.TreeMap.getElem?_insert, Ne.symm same]
    rw [entry]
    cases old : table.descriptors.get? n with
    | none => rfl
    | some x =>
      have ne : x.openFileId ≠ k.external.freshOpenFile := descriptor_ne_freshOpenFile atTable old
      simp only [Option.bind_some]
      change (k.external.openFiles.openFiles.insert k.external.freshOpenFile f).get? x.openFileId = _
      simp [Std.TreeMap.getElem?_insert, Ne.symm ne]


private theorem resolved {tid} {j s : KernelState} {jt st a b fd sf}
    (h : OpenAgree tid j.external s.external)
    (jrow : j.external.task? tid = some jt) (srow : s.external.task? tid = some st)
    (jtbl : j.external.fileTable? jt.fileTable = some a) (stbl : s.external.fileTable? st.fileTable = some b)
    (got : descriptorFile? s tid fd = some sf) :
    ∃ jf, descriptorFile? j tid fd = some jf ∧ jf.offset = sf.offset ∧ jf.status = sf.status := by
  simp only [descriptorFile?,srow,stbl,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at got
  obtain ⟨entry,slot,opened⟩ := got
  obtain ⟨je,jf,jhit,file,fields⟩ := h.fromSolo jrow srow jtbl stbl slot opened
  exact ⟨jf, by simpa only [descriptorFile?,jrow,jtbl,Option.bind_eq_bind,Option.bind_some,
    Std.TreeMap.get?_eq_getElem?,jhit] using file, fields⟩

private theorem ofResolved {tid} {j s : KernelState}
    (h : ∀ n f, descriptorFile? s tid n = some f →
      ∃ g, descriptorFile? j tid n = some g ∧ g.offset = f.offset ∧ g.status = f.status) :
    OpenAgree tid j.external s.external := by
  constructor
  intro jt st a b fd se sf jl sl ja sb slot opened
  obtain ⟨g,got,fields⟩ := h fd sf (by simpa only [descriptorFile?,sl,sb,Option.bind_eq_bind,Option.bind_some,
    Std.TreeMap.get?_eq_getElem?,slot] using opened)
  simp only [descriptorFile?,jl,ja,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at got
  obtain ⟨je,hit,file⟩ := got
  exact ⟨je,g,hit,file,fields⟩

/-- A common reserved fd can name distinct fresh descriptions. Old descriptor identities
are kept even when the two fresh cursors differ. -/
theorem openInstallAgree {tid} {j s : KernelState} {jt st a b}
    (prior : OpenAgree tid j.external s.external)
    (jl : j.external.task? tid = some jt) (sl : s.external.task? tid = some st)
    (ja : j.external.fileTable? jt.fileTable = some a) (sb : s.external.fileTable? st.fileTable = some b)
    (fd : Nat) (f g : OpenFile) (offset : f.offset = g.offset) (status : f.status = g.status) :
    OpenAgree tid (j.external.installOpenFile jt.fileTable fd f false)
      (s.external.installOpenFile st.fileTable fd g false) := by
  apply ofResolved (j := {j with external := j.external.installOpenFile jt.fileTable fd f false})
    (s := {s with external := s.external.installOpenFile st.fileTable fd g false})
  intro n file got
  rw [descriptorFile_installed sl sb] at got
  by_cases same : n = fd
  · rw [ite_eq_left same] at got
    cases Option.some.inj got
    exact ⟨f,by rw [descriptorFile_installed jl ja, ite_eq_left same],offset,status⟩
  · rw [ite_eq_right same] at got
    obtain ⟨jf,jhit,fields⟩ := resolved prior jl sl ja sb got
    exact ⟨jf,by rw [descriptorFile_installed jl ja, ite_eq_right same]; exact jhit,fields⟩


end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
