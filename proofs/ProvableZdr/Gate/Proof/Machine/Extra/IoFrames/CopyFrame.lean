import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.CopyRows
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.TransferFrame

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.TransferFrame
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

private theorem memoryObjects {k u : KernelData} (mem : Procs.MemoryFrame k u) : TransferObjects k u := by
  cases mem
  exact TransferObjects.same

theorem copy {k u : KernelData} {addr bytes} (copied : k.copyToUser addr bytes = some u) : TransferFrame k u :=
  ⟨IoRows.copy copied,memoryObjects (Procs.MemoryFrame.copy copied)⟩

theorem failed (k : KernelData) (addr n : Nat) : TransferFrame k (k.failedStore addr n) :=
  ⟨IoRows.failedStore k addr n,memoryObjects (Procs.MemoryFrame.failedStore k addr n)⟩

private theorem iovec_memory {k u : KernelData} {bufs : List Files.Iovec} {bytes : List UInt8}
    (stored : Files.writeIovecBytes k bufs bytes = some u) : TransferFrame k u ∧ Procs.MemoryFrame k u := by
  induction bufs generalizing k bytes with
  | nil => cases stored; exact ⟨.refl _, .refl _⟩
  | cons b rest ih =>
    cases bytes with
    | nil => cases stored; exact ⟨.refl _, .refl _⟩
    | cons x xs =>
      simp only [Files.writeIovecBytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at stored
      obtain ⟨m,one,more⟩ := stored
      obtain ⟨tail,mem⟩ := ih more
      exact ⟨(copy one).trans tail,(Procs.MemoryFrame.copy one).trans mem⟩

theorem iovec {k u : KernelData} {bufs bytes} (stored : Files.writeIovecBytes k bufs bytes = some u) :
    TransferFrame k u := (iovec_memory stored).1

theorem offset {k : KernelData} {id : OpenFileId} {f : OpenFile} (got : k.openFiles.openFiles.get? id = some f)
    (pos : Nat) : TransferFrame k (k.setOpenFileOffset id f pos) := by
  let new := k.setOpenFileOffset id f pos
  have atId : new.openFiles.openFiles.get? id = some {f with offset := pos} := by
    simp [new,KernelData.setOpenFileOffset,OpenFileTable.insert,Std.TreeMap.get?_eq_getElem?]
  have other (j : OpenFileId) (ne : j ≠ id) : new.openFiles.openFiles.get? j = k.openFiles.openFiles.get? j := by
    have cmp : compare id j ≠ .eq := fun eq => ne (Std.LawfulEqCmp.eq_of_compare eq).symm
    simp [new,KernelData.setOpenFileOffset,OpenFileTable.insert,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,cmp]
  refine ⟨IoRows.same,⟨rfl,?_,?_,?_,fun _ h => h⟩⟩
  · intro j
    change new.sockets.waitSocket? new.openFiles j = _
    unfold SocketTable.waitSocket?
    by_cases eq : j = id
    · subst j; rw [atId,got]; rfl
    · rw [other j eq]; rfl
  · intro j old row
    by_cases eq : j = id
    · subst j
      cases Option.some.inj (got.symm.trans row)
      exact ⟨_,atId,rfl,.inl rfl⟩
    · exact ⟨old,(other j eq).trans row,rfl,.inl rfl⟩
  · intro j absent
    by_cases eq : j = id
    · rw [eq,got] at absent; contradiction
    · exact (other j eq).trans absent

theorem iovecOffset {k u : KernelData} {bufs bytes id f} (stored : Files.writeIovecBytes k bufs bytes = some u)
    (source : k.openFiles.openFiles.get? id = some f) (n : Nat) : TransferFrame k (u.setOpenFileOffset id f n) := by
  obtain ⟨prior,mem⟩ := iovec_memory stored
  exact prior.trans (offset (by cases mem; exact source) n)

theorem copyOffset {k u : KernelData} {addr bytes id f} (stored : k.copyToUser addr bytes = some u)
    (source : k.openFiles.openFiles.get? id = some f) (n : Nat) : TransferFrame k (u.setOpenFileOffset id f n) := by
  apply (copy stored).trans
  apply offset
  cases Procs.MemoryFrame.copy stored
  exact source

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.TransferFrame
