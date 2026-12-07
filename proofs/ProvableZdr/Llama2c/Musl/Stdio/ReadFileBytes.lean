import ProvableZdr.Llama2c.Musl.Stdio.ReadFileRelease

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadFileVector
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Img ReadRequest

abbrev Pages := Std.TreeMap Nat BackingStore.PageId compare

def fileSlice (back : BackingStore) (pages : Pages) (off n : Nat) : List UInt8 :=
  (List.range n).map (fun i => FileContents.byte pages back (off+i))

theorem fileSlice_length (b pages off n) : (fileSlice b pages off n).length = n := by simp [fileSlice]

theorem fileSlice_byte (b pages off n i) (hi : i < n) :
    (fileSlice b pages off n)[i]'(by simpa only [fileSlice_length] using hi) = FileContents.byte pages b (off+i) := by
  simp [fileSlice]

theorem bounds {c k buf sp} {f : File c k} (r : ReadIovecRegularContext k (f.context buf sp).toTransfer)
    {n} (bounded : n ≤ r.bound) : n ≤ requested c ∧ n ≤ r.size-f.file.openFile.offset := by
  rw [r.bound_eq] at bounded
  change n ≤ min (requested c) (min maxRwCount (min (r.size-f.file.openFile.offset) _)) at bounded
  exact ⟨Nat.le_trans bounded (Nat.min_le_left ..),by omega⟩

theorem source {c k buf sp} (f : File c k) (r : ReadIovecRegularContext k (f.context buf sp).toTransfer)
    {size pages} (known : k.fileSystem.contents.get? f.file.file = some (.known size pages))
    {n} (bounded : n ≤ r.bound) :
    readIovecTransferBytes k r n = fileSlice k.backing pages f.file.openFile.offset n ∧
    n ≤ requested c ∧ n ≤ size-f.file.openFile.offset := by
  have raw := r.contentsPresent
  change k.fileSystem.contents.get? f.file.file = some (.known r.size r.pages) at raw
  have same := Option.some.inj (raw.symm.trans known)
  obtain ⟨sz,ps⟩ := FileContents.known.inj same
  obtain ⟨fits,avail⟩ := bounds r bounded
  refine ⟨?_,fits,sz ▸ avail⟩
  simp only [readIovecTransferBytes,FileContents.read,Option.getD_some,fileSlice]
  change (List.range (min n (r.size-f.file.openFile.offset))).map _ = _
  rw [Nat.min_eq_left avail,ps]; rfl

/-- An accepted readv either failed with no memory change, or copied this
exact slice of the backing file into the two release iovecs and advanced
the shared description's offset. A zero success requires EOF. -/
inductive Result {c k} (f : File c k) (buf : Ptr) (size : Nat) (pages : Pages) : Ptr → KernelData → Prop
  | error (e : ReadError) : Result f buf size pages e.toErrno.result k
  | copied (n : Nat) (out : KernelData) (request : n ≤ requested c) (available : n ≤ size-f.file.openFile.offset)
    (eof : n = 0 → size ≤ f.file.openFile.offset)
    (write : writeIovecBytes k (entries c buf) (fileSlice k.backing pages f.file.openFile.offset n) = some out) :
    Result f buf size pages (BitVec.ofNat 64 n)
      (out.setOpenFileOffset f.file.entry.openFileId f.file.openFile (f.file.openFile.offset+n))

theorem exactBytes {c k buf sp size pages v out} (f : File c k)
    (known : k.fileSystem.contents.get? f.file.file = some (.known size pages)) (effect : Effect f buf sp v out) :
    Result f buf size pages v out := by
  rcases effect with ⟨rfl,rfl⟩|effect
  · exact .error .copyFault
  cases effect with
  | failed e => exact .error e
  | transferred success copied write =>
    obtain ⟨bytes,req,avail⟩ := source f success.regular known success.count.bounded
    rw [bytes] at write
    apply Result.copied _ _ req avail _ write
    intro zero
    rcases success.count.allowedOfZero zero with empty|eof
    · change requested c = 0 at empty; unfold requested at empty; omega
    · have raw := success.regular.contentsPresent
      change k.fileSystem.contents.get? f.file.file = some (.known _ _) at raw
      have sz := (FileContents.known.inj (Option.some.inj (raw.symm.trans known))).1
      exact sz ▸ eof
  | stopped stopped copied write =>
    obtain ⟨bytes,req,avail⟩ := source f stopped.regular known stopped.copied.property
    rw [bytes] at write
    by_cases zero : stopped.copied.val = 0
    · rw [zero] at write
      change some k = some copied at write
      cases write
      simp only [zero,↓reduceIte]; exact .error .copyFault
    · simp only [ite_eq_right zero]
      exact .copied _ _ req avail (fun eq => False.elim (zero eq)) write

end ProvableZdr.Llama2c.Musl.Stdio.ReadFileVector
