import ProvableZdr.Llama2c.ReadCheckpoint.FileOffset
import ProvableZdr.Llama2c.ReadCheckpoint.OpenedFile
import ProvableZdr.Llama2c.ReadCheckpoint.Source
import ProvableZdr.Llama2c.Musl.Stdio.ReadFileKernelFrame

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Img Llama2c.Calls Mallocng

/-- fd 3 still names the same read-only checkpoint, with this kernel offset. -/
def AtOffset (m : KernelData) (id : FileId) (pos : Nat) : Prop := FileOffset m 3 id pos

/-- Inode metadata used by the regular read syscall. -/
def RegularTmpfs (fs : FileSystem) (id : FileId) : Prop :=
  ∃ md, fs.metadata.get? id = some md ∧ md.kind = .regular ∧ md.fileSystemType = some .tmpfs

namespace AtOffset

theorem kept {m k id pos ws} (h : AtOffset m id pos) (fr : KeptBytes m k ws) : AtOffset k id pos :=
  FileOffset.kept h fr

theorem afterHeap {m k id pos a H depth} (h : AtOffset m id pos)
    (fr : HeapFrame a m k H depth) : AtOffset k id pos :=
  FileOffset.afterHeap h fr

theorem phase {m k id pos t} (h : AtOffset m id pos) (p : PhaseChanged m k t)
    (active : m.current=some t) : AtOffset k id pos :=
  FileOffset.phase h p active

/-- Construct the regular read descriptor and identify the precise starting byte. -/
theorem fileOfMetadata {c : Call} {m id pos} (h : AtOffset m id pos)
    (inode : RegularTmpfs m.fileSystem id)
    (limit : pos+ReadRequest.requested c≤maxFileOffset) :
    ∃ f : ReadFileVector.File c m, f.file.descriptor=3 ∧ f.file.file=id ∧ f.file.openFile.offset=pos := by
  obtain ⟨table,entry,sel,number,desc⟩ := h
  obtain ⟨metadata,found,reg,tmp⟩ := inode
  let opened : OpenFile := {OpenLookup.releaseFile id with offset:=pos}
  let context : FileContext m table :=
    ⟨⟨3,entry,opened,number,desc⟩,id,metadata,rfl,found⟩
  have readable : OpenFile.Readable opened := by
    constructor
    · change (((0x8000 : BitVec 32) &&& OpenFlags.O_PATH) != 0)=false
      decide
    · exact .inl (by change Nat.mod 32768 4=0; decide)
  exact ⟨⟨table,sel,context,readable,reg,tmp,limit⟩,rfl,rfl,rfl⟩

theorem file {c : Call} {m id pos initial bytes} (h : AtOffset m id pos)
    (tree : m.fileSystem=initial.external.fileSystem) (inode : Spec.Llama2c.FileIs initial id bytes)
    (limit : pos+ReadRequest.requested c≤maxFileOffset) :
    ∃ f : ReadFileVector.File c m, f.file.descriptor=3 ∧ f.file.file=id ∧ f.file.openFile.offset=pos :=
  FileOffset.file h tree inode limit

/-- A callback can fetch ahead into the FILE buffer. Track the count
advanced by the kernel even when it exceeds the bytes delivered to fread. -/
theorem afterRead {a o rs id pos} (h : AtOffset a.caller.mem id pos)
    (fd : a.fd=3) (p : ReadFile.Post a o rs) (ready : ReadFile.Ready a) :
    ∃ n, n≤ReadRequest.requested a.caller ∧ n≤a.size-pos ∧
      (word o.values 0).toNat=min n (word a.caller.args 2).toNat ∧ AtOffset o.store id (pos+n) :=
  FileOffset.afterRead h (fd ▸ rfl) p ready

end AtOffset

private theorem offsetAfterOpen {a tid o rs H} (actual : Fopen.HeapAt a tid o rs H)
    (check : a.token=false) (nonzero : word o.values 0≠0)
    {table : FileTable} (initial : a.caller.mem.currentFileTable?=some table) : AtOffset o.store a.checkpoint 0 := by
  cases actual with
  | denied _ _ no => exact (nonzero no).elim
  | failed _ _ _ _ _ _ _ no => exact (nonzero no).elim
  | @opened e m v inner mid ans H r saved child _ ended nz _ store =>
    obtain ⟨k,ret,back⟩ := r.result
    have active := r.before.current.symm.trans r.current
    have next := (Fopen.memory ret).1.trans r.current
    have fr := StackWords.save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem
    have tab : (Fopen.input a.caller).currentFileTable?=some table := by
      obtain ⟨_,eq⟩ := fr.eq; change (StackWords.save _ _ _).currentFileTable?=_; rw [eq]; exact initial
    rw [check] at ret
    have start : AtOffset k a.checkpoint 0 :=
      opened_of_returned ret (by decide) ((Close.phase_table r.before active).trans tab)
    have live := ((start.phase back next).kept child.frame).kept (Fdopen.prefixFrame inner)
    obtain ⟨args,allocated,A,_,fail|done_⟩ := ended
    · exact (nz fail.1).elim
    · obtain ⟨_,endFrame,_⟩ := done_.frame
      rw [store]
      exact (live.afterHeap A.heap.frame).kept endFrame

theorem AtEntry.openedOffset {c initial entryTid body s E H tp above phase tid v m rs}
    (entry : AtEntry c initial entryTid body s E H tp above phase tid)
    (opened : OpenedStream (openContext c initial entryTid body s E H tp (above+96) phase) tid v m rs)
    (nonzero : word v 0≠0) : AtOffset m s.ckpt 0 := by
  obtain ⟨_,_,actual,_⟩ := opened
  obtain ⟨tab,_,_,sel,_⟩ := entry.stdio.staticFds 0 (by decide)
  apply offsetAfterOpen actual rfl nonzero (table:=tab)
  obtain ⟨_,mem⟩ := (entryFrame c).eq
  change (entryStore c).currentFileTable?=_
  rw [mem]; exact sel

end ProvableZdr.Llama2c.ReadCheckpoint
