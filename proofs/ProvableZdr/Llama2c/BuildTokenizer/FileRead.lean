import ProvableZdr.Llama2c.BuildTokenizer.FileSource
import ProvableZdr.Llama2c.BuildTokenizer.FileLookahead
import ProvableZdr.Llama2c.ReadCheckpoint.RefillKernel

namespace ProvableZdr.Llama2c.BuildTokenizer.File
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Mallocng ReadRequest

/-- Bytes in the hardware return store, indexed from the open file's cursor
    before the syscall. A fetch can advance it farther than the delivered count. -/
structure Transfer (a : ReadFile.Activation) (o : Fread.Out) (id : FileId) (pos n : Nat) (bytes : List UInt8) : Prop where
  requested : n≤ReadRequest.requested a.caller
  available : pos+n≤bytes.length
  delivered : (word o.values 0).toNat=min n (word a.caller.args 2).toNat
  next : At o.store id (pos+n)
  destination : ∀ i<(word o.values 0).toNat, memLoad o.store (word a.caller.args 6+BitVec.ofNat 64 i) 8=(bytes.getD (pos+i) 0).toBitVec
  directOnly : n≤directLength a.caller → ∀ off∈[8,16],
    field o.store (word a.caller.args 7) off 64=field a.caller.mem (word a.caller.args 7) off 64
  buffer : directLength a.caller<n → Lookahead a o n (fun i => (bytes.getD (pos+i) 0).toBitVec)

/-- Follow the one accepted read/readv reply, the kernel's offset update, and
    the userspace FILE cursor and byte stores to the public callback return. -/
theorem At.read {a : ReadFile.Activation} {o log id pos pages bytes}
    (start : At a.caller.mem id pos) (fd : a.fd=4) (r : ReadFile.Ready a)
    (p : ReadFile.Post a o log) (image : Llama2c.ReadCheckpoint.FileImage a.caller.mem id pages bytes)
    (bound : pos≤bytes.length) (system : Basic.Space.FilesApart a.caller.mem)
    (writes : ∀ w∈StackWords.ranges a.caller (spills a.caller a.buf), Writable Img.code a.caller.mem w.1 w.2)
    (scratch : ReadFile.ScratchApart a.caller a.buf)
    (separate : Apart a.caller.mem a.buf 1024 (ReadReply.lastByte a.caller) 1) :
    ∃ n, Transfer a o id pos n bytes := by
  have ⟨_,position,sizeEq,pagesEq⟩ := start.source fd image
  obtain ⟨table,entry,selected,slot,description⟩ := start
  have num : a.source.file.file.descriptor=4 := a.source.descriptor.trans (fd ▸ rfl)
  have root := a.source.file.file.descriptorPresent
  cases Option.some.inj (a.source.file.selected.symm.trans selected)
  rw [num] at root
  have idEntry := Option.some.inj (root.symm.trans slot)
  have initial := a.source.file.file.openFilePresent
  rw [idEntry,description] at initial
  have initial := Option.some.inj initial.symm
  obtain ⟨_,_,before,_,tid,raw,out,m,v,file,_,cur,inc,_,opened,_,same,data,back,actual⟩ := p
  have fr := ReadRequest.frame a.caller a.buf
  have tab := (ReadFile.KernelFrame.kept fr).table.trans selected
  have sel := (Close.phase_table inc (inc.current.symm.trans cur)).trans tab
  have across := ReadFile.Across.of_data inc cur data back
  have phase := back.memory (data.current.trans cur)
  obtain ⟨_,stores,_⟩ := actual.writes r.scratch across
  have finish {n} (offset : At out id (pos+n)) : At o.store id (pos+n) :=
    (offset.phase back (data.current.trans cur)).kept stores
  have desc := opened.trans initial
  have entryEq := same.trans idEntry
  have img := image.kept fr system writes
  have kernel := inc.memory (inc.current.symm.trans cur)
  have source (j : Nat) (hj : pos+j<bytes.length) :
      FileContents.byte a.pages before.external.backing (file.file.openFile.offset+j)=bytes.getD (pos+j) 0 := by
    rw [opened,position,pagesEq,kernel.2,img.byte _ hj,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]
  cases data with
  | error e =>
    have neg : ¬0<e.toErrno.result.toInt := by cases e <;> decide
    have cursor := zeroCursors r actual across neg scratch
    rw [ReadFile.Returned,ite_eq_right neg] at actual
    have ax := actual.2.2.2.1
    refine ⟨0,Nat.zero_le _,by simpa using bound,by rw [ax,Nat.zero_min]; rfl,finish ?_,?_,fun _ => cursor,by omega⟩
    · refine ⟨_,entry,sel,slot,?_⟩
      rw [←entryEq,file.file.openFilePresent,desc,Nat.add_zero]
    · simp [ax]
  | copied n mid req avail _ frCopy direct buffered =>
    rw [opened,position,sizeEq] at avail
    have limit : pos+n≤bytes.length := by omega
    have got : (word o.values 0).toNat=min n (word a.caller.args 2).toNat := by
      by_cases z : n=0
      · subst n
        rw [ReadFile.Returned,ite_eq_right (by decide : ¬0<(BitVec.ofNat 64 0).toInt)] at actual
        rw [actual.2.2.2.1,Nat.zero_min]; rfl
      · exact ReadFile.positiveCount actual rfl (by omega) req a.source.small r.input.positive
    have loaded (x : Ptr) : memLoad m x 8=(memByte mid x).toBitVec := by
      apply (Musl.memLoad_of_memory phase.1 phase.2 x 8).trans
      change memLoad mid x 8=(memByte mid x).toBitVec
      simp [memLoad]
    have buf (i : Nat) (hi : i<n-directLength a.caller) :
        memLoad m (a.buf+BitVec.ofNat 64 i) 8=(bytes.getD (pos+(directLength a.caller+i)) 0).toBitVec := by
      rw [loaded,buffered i hi,source _ (by omega)]
    refine ⟨n,req,limit,got,finish ?_,?_,?_,fun l => lookahead r actual across.space req l _ buf separate⟩
    · obtain ⟨_,rfl⟩ := frCopy.eq
      exact ⟨_,entry,sel,slot,by simp [KernelData.setOpenFileOffset,OpenFileTable.insert,entryEq,desc]⟩
    · by_cases nz : 0<n
      · apply actual.destination r across.space rfl nz req
        · intro i hi
          rw [loaded,direct i hi,source _ (by omega)]
        · intro l
          simpa using buf 0 (by omega)
      · rw [got]; simp [show n=0 by omega]
    · intro short
      by_cases nz : 0<n
      · exact shortCursors r actual across req nz short
      · obtain rfl : n=0 := by omega
        exact zeroCursors r actual across (by decide) scratch

end ProvableZdr.Llama2c.BuildTokenizer.File
