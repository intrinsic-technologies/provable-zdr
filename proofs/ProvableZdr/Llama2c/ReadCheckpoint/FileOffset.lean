import ProvableZdr.Llama2c.ReadCheckpoint.OpenedFile
import ProvableZdr.Llama2c.ReadCheckpoint.HeaderSource
import ProvableZdr.Llama2c.ReadCheckpoint.Source
import ProvableZdr.Llama2c.Musl.Stdio.ReadFileKernelFrame

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Img Llama2c.Calls Mallocng

/-- A regular descriptor still selects its original frozen file at this
    offset. The checkpoint uses fd 3 and the tokenizer uses fd 4. -/
def FileOffset (m : KernelData) (fd : Nat) (id : FileId) (pos : Nat) : Prop :=
  ∃ table entry, m.currentFileTable?=some table ∧ table.descriptors.get? fd=some entry ∧
    m.openFiles.openFiles.get? entry.openFileId=some {OpenLookup.releaseFile id with offset:=pos}

/-- Construct the regular read descriptor and identify the precise starting byte. -/
theorem FileOffset.file {c : Call} {m id pos fd initial bytes} (h : FileOffset m fd id pos)
    (tree : m.fileSystem=initial.external.fileSystem) (inode : Spec.Llama2c.FileIs initial id bytes)
    (limit : pos+ReadRequest.requested c≤maxFileOffset) :
    ∃ f : ReadFileVector.File c m, f.file.descriptor=fd ∧ f.file.file=id ∧ f.file.openFile.offset=pos := by
  obtain ⟨table,entry,sel,number,desc⟩ := h
  obtain ⟨metadata,_,found,reg,tmp,_⟩ := inode
  let opened : OpenFile := {OpenLookup.releaseFile id with offset:=pos}
  let context : FileContext m table :=
    ⟨⟨fd,entry,opened,number,desc⟩,id,metadata,rfl,tree ▸ found⟩
  have readable : OpenFile.Readable opened := by
    constructor
    · change (((0x8000 : BitVec 32) &&& OpenFlags.O_PATH) != 0)=false
      decide
    · exact .inl (by change Nat.mod 32768 4=0; decide)
  exact ⟨⟨table,sel,context,readable,reg,tmp,limit⟩,rfl,rfl,rfl⟩

theorem FileOffset.kept {fd m k id pos ws} (h : FileOffset m fd id pos) (fr : KeptBytes m k ws) : FileOffset k fd id pos := by
  obtain ⟨_,rfl⟩ := fr.eq; exact h

theorem FileOffset.afterHeap {fd m k id pos a H depth} (h : FileOffset m fd id pos)
    (fr : HeapFrame a m k H depth) : FileOffset k fd id pos := by
  obtain ⟨table,entry,sel,number,desc⟩ := h
  exact ⟨table,entry,fr.currentFileTable.trans sel,number,fr.openFile_static desc (.inl ⟨id,rfl⟩)⟩

theorem FileOffset.phase {fd m k id pos t} (h : FileOffset m fd id pos) (p : PhaseChanged m k t)
    (active : m.current=some t) : FileOffset k fd id pos := by
  obtain ⟨table,entry,sel,number,desc⟩ := h
  have files := congrArg KernelData.openFiles p.eq_tasks
  exact ⟨table,entry,(Close.phase_table p active).trans sel,number,files ▸ desc⟩

theorem FileOffset.afterRead {a o rs id fd pos} (h : FileOffset a.caller.mem fd id pos)
    (number : a.fd.toNat=fd) (p : ReadFile.Post a o rs) (ready : ReadFile.Ready a) :
    ∃ n, n≤ReadRequest.requested a.caller ∧ n≤a.size-pos ∧
      (word o.values 0).toNat=min n (word a.caller.args 2).toNat ∧ FileOffset o.store fd id (pos+n) := by
  obtain ⟨table,entry,selected,slot,description⟩ := h
  have num : a.source.file.file.descriptor=fd := a.source.descriptor.trans number
  have root := a.source.file.file.descriptorPresent
  cases Option.some.inj (a.source.file.selected.symm.trans selected)
  rw [num] at root
  have idEntry := Option.some.inj (root.symm.trans slot)
  have initial := a.source.file.file.openFilePresent
  rw [idEntry,description] at initial
  have initial := Option.some.inj initial.symm
  obtain ⟨_,_,before,_,tid,raw,out,m,v,file,_,cur,inc,_,opened,_,same,data,back,actual⟩ := p
  have cf := ReadRequest.frame a.caller a.buf
  have tab := (ReadFile.KernelFrame.kept cf).table.trans selected
  have sel := (Close.phase_table inc (inc.current.symm.trans cur)).trans tab
  obtain ⟨_,stores,_⟩ := actual.writes ready.scratch (ReadFile.Across.of_data inc cur data back)
  have handoff {n} (offset : FileOffset out fd id (pos+n)) : FileOffset o.store fd id (pos+n) :=
    (offset.phase back (data.current.trans cur)).kept stores
  have desc := opened.trans initial
  have entryEq := same.trans idEntry
  cases data with
  | error e =>
    have neg : ¬0<e.toErrno.result.toInt := by cases e <;> decide
    rw [ReadFile.Returned,ite_eq_right neg] at actual
    refine ⟨0,Nat.zero_le _,Nat.zero_le _,?_,handoff ?_⟩
    · rw [actual.2.2.2.1,Nat.zero_min]; rfl
    refine ⟨_,entry,sel,slot,?_⟩
    rw [←entryEq,file.file.openFilePresent,desc,Nat.add_zero]
  | copied n dst limit avail _ frame _ _ =>
    have position := congrArg OpenFile.offset desc
    change file.file.openFile.offset=pos at position
    have delivered : (word o.values 0).toNat=min n (word a.caller.args 2).toNat := by
      by_cases zero : n=0
      · subst n
        rw [ReadFile.Returned,ite_eq_right (by decide : ¬0<(BitVec.ofNat 64 0).toInt)] at actual
        rw [actual.2.2.2.1,Nat.zero_min]; rfl
      · exact ReadFile.positiveCount actual rfl (Nat.pos_of_ne_zero zero) limit a.source.small ready.input.positive
    refine ⟨n,limit,position ▸ avail,delivered,handoff ?_⟩
    obtain ⟨_,rfl⟩ := frame.eq
    refine ⟨_,entry,sel,slot,?_⟩
    simp [KernelData.setOpenFileOffset,OpenFileTable.insert,entryEq,desc]

theorem FileOffset.sourceFields {a : ReadFile.Activation} {fd id pos bytes pages}
    (at_ : FileOffset a.caller.mem fd id pos) (image : FileImage a.caller.mem id pages bytes) (number : a.fd.toNat=fd) :
    a.source.file.file.file=id ∧ a.source.file.file.openFile.offset=pos ∧ a.size=bytes.length ∧ a.pages=pages := by
  obtain ⟨table,entry,selected,slot,description⟩ := at_
  cases Option.some.inj (a.source.file.selected.symm.trans selected)
  have root := a.source.file.file.descriptorPresent
  have num : a.source.file.file.descriptor=fd := a.source.descriptor.trans number
  rw [num] at root
  have same := Option.some.inj (root.symm.trans slot)
  have desc := a.source.file.file.openFilePresent
  rw [same,description] at desc
  have eq := Option.some.inj desc.symm
  have target := a.source.file.file.targetIsFile
  rw [eq] at target
  have inode : a.source.file.file.file=id := (OpenTarget.file.inj target).symm
  have contents := a.source.contents
  rw [inode,image.contents] at contents
  have ⟨len,pagesEq⟩ := FileContents.known.inj (Option.some.inj contents.symm)
  exact ⟨inode,congrArg OpenFile.offset eq,len,pagesEq⟩

end ProvableZdr.Llama2c.ReadCheckpoint
