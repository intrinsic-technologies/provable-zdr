import ProvableZdr.Mallocng.AllocMeta.Frame
import ProvableZdr.Spec.Llama2c.TtyLaunch
import LinuxUserProofs.VM.ReadFile

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng
open Spec.Llama2c

/-- Exactly the inode table and backing bytes needed to identify a refill. -/
structure FileImage (m : KernelData) (file : FileId) (pages : Std.TreeMap Nat BackingStore.PageId compare) (bytes : List UInt8) : Prop where
  contents : m.fileSystem.contents.get? file = some (.known bytes.length pages)
  byte : ∀ i (hi : i < bytes.length), FileContents.byte pages m.backing i = bytes[i]

namespace FileImage

theorem ofWholeRead {m : KernelData} {file bytes pages}
    (contents : m.fileSystem.contents.get? file = some (.known bytes.length pages))
    (whole : FileContents.read (.known bytes.length pages) m.backing 0 bytes.length = some bytes) :
    FileImage m file pages bytes := by
  refine ⟨contents,?_⟩
  rw [file_read_whole] at whole
  have e := Option.some.inj whole
  intro i hi
  have out := congrArg (fun xs : List UInt8 => xs[i]?) e
  simpa only [List.getElem?_map,List.getElem?_range hi,Option.map_some,List.getElem?_eq_getElem hi,
    Option.some.injEq] using out

theorem atLaunch {initial : KernelState} {file bytes} (h : FileIs initial file bytes) :
    ∃ pages, FileImage initial.external file pages bytes := by
  obtain ⟨_,pages,_,_,_,_,_,_,_,_,contents,_,whole⟩ := h
  exact ⟨pages,ofWholeRead contents whole⟩

theorem preserve {m k : KernelData} {file pages bytes} (h : FileImage m file pages bytes)
    (fs : k.fileSystem=m.fileSystem) (keeps : ∀ pg ∈ m.fileSystem.pages, ∀ off, off<BackingStore.pageSize →
      k.backing.read pg off=m.backing.read pg off) : FileImage k file pages bytes := by
  refine ⟨fs ▸ h.contents,?_⟩
  intro i hi
  rw [←h.byte i hi]
  unfold FileContents.byte
  split
  · rfl
  · rename_i pg hit
    apply keeps pg _ _ (Nat.mod_lt _ (by decide))
    apply List.mem_flatMap.mpr
    refine ⟨(file,.known bytes.length pages),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h.contents,?_⟩
    exact List.mem_map.mpr ⟨(_,pg),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hit,rfl⟩

theorem afterHeap {c o H depth file pages bytes request} (h : FileImage c.call.mem file pages bytes)
    (post : HeapPost c o H depth request) : FileImage o.store file pages bytes :=
  h.preserve post.frame.files.1 post.frame.files.2

theorem kept {m k file pages bytes ws} (h : FileImage m file pages bytes)
    (fr : KeptBytes m k ws) (separate : Basic.Space.FilesApart m)
    (writes : ∀ w∈ws, Writable Img.code m w.1 w.2) : FileImage k file pages bytes := by
  obtain ⟨_,rfl⟩ := fr.eq
  exact h.preserve rfl (fun pg hp off bound => fr.cells pg off bound (fun w hw j hj loc =>
    writable_noFile separate (writes w hw) hj loc hp))

theorem headerByte {m f pages body} (h : FileImage m f pages (ckptBytes body))
    (i : Nat) (hi : i < header.length) : FileContents.byte pages m.backing i = header[i] := by
  have e := h.byte i (by unfold ckptBytes; simp; omega)
  simpa only [ckptBytes,List.getElem_append_left hi] using e

end FileImage
end ProvableZdr.Llama2c.ReadCheckpoint
