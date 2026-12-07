import ProvableZdr.Llama2c.Musl.Stdio.ReadVectors
import LinuxUserProofs.VM.Readv
import LinuxUserProofs.VM.ReadFile

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadFileVector
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Img ReadRequest

/-- Regular descriptor and offset for either frozen input file. The array
import and readable range are checked separately by the kernel model. -/
structure File (c : Call) (k : KernelData) where
  table : FileTable
  selected : k.currentFileTable? = some table
  file : FileContext k table
  readable : OpenFile.Readable file.openFile
  regular : file.metadata.kind = .regular
  tmpfs : file.metadata.fileSystemType = some .tmpfs
  valid : TransferRangeValid file.openFile.offset (requested c)

abbrev File.context {c k} (f : File c k) (buf : Ptr) (sp : AddressSpace) : Readv.Context k f.table :=
  { f.file with space := sp, iovecs := ⟨entries c buf,requested c⟩,readable := f.readable,rangeValid := f.valid }

theorem vfs {c k sp growths cpu} (f : File c k) (a : RawArguments) (sel : k.currentSpace? = some sp)
    (fd : (a.arg1.setWidth 32).toNat = f.file.descriptor) (answers : List Answer) :
    (Readv.execute (Readv.Arguments.decode a)).run ⟨k,answers,[],growths,cpu⟩ =
      (Outcome.returns <$> Readv.executeFile f.file.toDescriptorContext sp a.arg2 (a.arg3.setWidth 32)).run ⟨k,answers,[],growths,cpu⟩ := by
  let d := f.file.toDescriptorContext
  have found := descriptorContext_run k f.table d.descriptor d.entry d.openFile ⟨k,answers,[],growths,cpu⟩
    d.descriptorPresent d.openFilePresent
  have readable : d.openFile.readable? = some ⟨f.readable⟩ := by simp [OpenFile.readable?,d,f.readable]
  have checked : checkReadVector "readv" d = pure (.ok ⟨f.readable⟩) := by
    simp only [checkReadVector,readable,transferSupport,d,f.file.targetIsFile,OpenTarget.properties,pure_bind]
  have route : FileOperations.readv d sp a.arg2 (a.arg3.setWidth 32) =
      Outcome.returns <$> Readv.executeFile d sp a.arg2 (a.arg3.setWidth 32) := by
    simp only [FileOperations.readv,d,f.file.targetIsFile]
  change (descriptorContext? k f.table f.file.descriptor).run ⟨k,answers,[],growths,cpu⟩ = pure (some d,⟨k,answers,[],growths,cpu⟩) at found
  simp only [Readv.execute,Readv.Arguments.decode,getFileTable,getAddressSpace,StateT.run_bind,StateT.run_get,pure_bind,
    f.selected,sel,StateT.run_pure,fd,found]
  change ((checkReadVector "readv" d).run _ >>= _) = _
  rw [checked]; exact congrArg (fun cmd : SysM Outcome => cmd.run ⟨k,answers,[],growths,cpu⟩) route

/-- The accessible prefix covers each writable destination, up to the
amount the kernel can take from this pair of vectors. -/
theorem access {c buf k sp} (h : VectorRoom c buf k sp)
    (dest : Writable code k (word c.args 6) (directLength c)) (buffer : Writable code k buf 1024) (n : Nat) :
    IovecsAccessOk k .write (entries c buf) n := by
  have part (p : Ptr) (len want : Nat) (wr : Writable code k p len) :
      AccessOk k .write p.toNat (min want len) := by
    have sub := wr.sub (b:=p) (k:=min want len) (Nat.le_refl _) (Nat.add_le_add_left (Nat.min_le_right want len) p.toNat)
    have all := accessiblePrefix_of_accessible k p (min want len) .Memory_Write (.inr rfl) sub.2.1 sub.1 h.allocated
    have same : Memory.space k = sp := congrArg (fun s : Option AddressSpace => s.getD {}) h.selected
    change (Memory.space k).accessiblePrefix k.backing .write p.toNat (min want len) = _ at all
    rw [same] at all; exact AccessOk.of_full h.selected all
  exact ⟨part _ _ _ dest,part _ _ _ buffer,trivial⟩

/-- Known tmpfs contents determine the regular context and the upper bound
that Linux uses for short transfers and copies stopped by a fault. -/
theorem resolve {c k} (f : File c k) (buf : Ptr) (sp : AddressSpace) {size pages}
    (contents : k.fileSystem.contents.get? f.file.file = some (.known size pages)) :
    ∃ r : ReadIovecRegularContext k (f.context buf sp).toTransfer,
      readIovecRegularContext? k (f.context buf sp).toTransfer = some r ∧ r.size = size ∧ r.pages = pages := by
  have kind : (f.context buf sp).toTransfer.kind = .regular := f.regular
  change k.fileSystem.contents.get? (f.context buf sp).toTransfer.file = some (.known size pages) at contents
  unfold readIovecRegularContext?
  split <;> rename_i hk <;> try (rw [kind] at hk; contradiction)
  split <;> rename_i hc <;> rw [contents] at hc <;> cases hc
  exact ⟨_,rfl,rfl,rfl⟩

end ProvableZdr.Llama2c.Musl.Stdio.ReadFileVector
