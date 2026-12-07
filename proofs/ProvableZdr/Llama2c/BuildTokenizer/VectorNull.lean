import ProvableZdr.Llama2c.Musl.Stdio.ReadFileRelease

namespace ProvableZdr.Llama2c.BuildTokenizer.VectorNull
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Musl.Stdio.ReadRequest Musl.Stdio.ReadFileVector

theorem emptyPrefix (sp : AddressSpace) (b : BackingStore) (n : Nat) (hole : sp.mappingAt? 0=none) :
    sp.accessiblePrefix b .write 0 n = 0 := by
  unfold AddressSpace.accessiblePrefix
  split
  · rfl
  · generalize BackingStore.pagesSpanned 0 n = pages
    change sp.mapping? 0=none at hole
    cases pages <;> simp [AddressSpace.accessiblePrefix.go,hole]

/-- Linux cannot grow a stack down to zero when the deployed mmap floor
    is positive. The failed copy at zero also cannot be past file EOF. -/
theorem access (k : KernelData) (sp : AddressSpace) (n minimum : Nat)
    (selected : k.currentSpace?=some sp) (hole : sp.mappingAt? 0=none)
    (floor : k.mmapMinAddr=.known minimum) (positive : 0<minimum) : AccessOk k .write 0 n := by
  intro t current
  have sel : k.space? t.space=some sp := by simpa [KernelData.currentSpace?,current] using selected
  have recorded : k.mmapMinAddr.toOption = some minimum := congrArg Recorded.toOption floor
  have reach := emptyPrefix sp k.backing n hole
  constructor
  · simp [KernelData.pastEndStop?,sel,reach,hole,guard]
  · intro other found
    obtain rfl := Option.some.inj (found.symm.trans sel)
    right
    intro start count perm kind
    simp only [StackGrowth.accessOutcome,sel,reach,Nat.add_zero]
    intro grew
    split at grew <;> try contradiction
    unfold StackGrowth.outcome at grew
    simp only [sel,Nat.zero_div,Nat.zero_mul,KernelData.mmapMinAddrAtLeast,recorded,Option.getD_some,positive,
      decide_true,Bool.true_or,↓reduceIte] at grew
    split at grew <;> try contradiction
    split at grew <;> try contradiction
    split at grew <;> contradiction

/-- A nonempty first iovec at zero has no accessible prefix. This fixes
    the count bound even if the second iovec is entirely writable. -/
theorem bound {c k sp buf} (f : File c k) (r : ReadIovecRegularContext k (f.context buf sp).toTransfer)
    (null : word c.args 6=0) (nonempty : 0 < directLength c) (hole : sp.mappingAt? 0=none) : r.bound=0 := by
  have byte : sp.readByte? k.backing .write 0=none := by simp [AddressSpace.readByte?,AddressSpace.resolve,hole]
  have failed : (sp.readPrefix k.backing .write 0 (directLength c)).bytes=[] := by
    cases n : directLength c with
    | zero => rw [n] at nonempty; contradiction
    | succ n => simp [AddressSpace.readPrefix,byte]
  rw [r.bound_eq]
  change transferBound (requested c) _ (iovecsAccessible sp k .write (entries c buf))=0
  have stop : iovecsAccessible sp k .write (entries c buf)=0 := by
    unfold entries
    rw [null,iovecsAccessible]
    change (if (sp.readPrefix k.backing .write 0 (directLength c)).bytes.length < directLength c then _ else _) = 0
    rw [failed]
    simp only [List.length_nil,ite_eq_left nonempty]
    change (sp.readPrefix k.backing .write 0 (directLength c)).bytes.length=0
    rw [failed]; rfl
  rw [stop]
  simp [transferBound]

/-- The sole normal result with a null first destination is EOF. Its
    offset write uses the original offset. Errors preserve the entire kernel. -/
inductive Result {c k} (f : File c k) : Ptr → KernelData → Prop
  | error (e : ReadError) : Result f e.toErrno.result k
  | eof (size pages) (known : k.fileSystem.contents.get? f.file.file=some (.known size pages))
      (atEnd : size ≤ f.file.openFile.offset) :
      Result f 0 (k.setOpenFileOffset f.file.entry.openFileId f.file.openFile f.file.openFile.offset)

theorem result {c k sp buf raw out} (f : File c k) (hole : sp.mappingAt? 0=none)
    (null : word c.args 6=0) (nonempty : 0 < directLength c) (effect : Effect f buf sp raw out) : Result f raw out := by
  rcases effect with ⟨rfl,rfl⟩|transfer_
  · exact .error .copyFault
  cases transfer_ with
  | failed e => exact .error e
  | transferred s copied write =>
    have z := bound f s.regular null nonempty hole
    have n : s.count.val=0 := Nat.eq_zero_of_le_zero (Nat.le_trans s.count.bounded (Nat.le_of_eq z))
    have bs : readIovecTransferBytes k s.regular 0=[] := by simp [readIovecTransferBytes,FileContents.read]
    rw [n,bs] at write
    change some k=some copied at write
    obtain rfl := Option.some.inj write
    rw [n,Nat.add_zero]
    rcases s.count.allowedOfZero n with none|atEnd
    · change directLength c+1024=0 at none; omega
    · exact .eof _ _ s.regular.contentsPresent atEnd
  | stopped s copied write =>
    have z := bound f s.regular null nonempty hole
    have n : s.copied.val=0 := Nat.eq_zero_of_le_zero (Nat.le_trans s.copied.property (Nat.le_of_eq z))
    have bs : readIovecTransferBytes k s.regular 0=[] := by simp [readIovecTransferBytes,FileContents.read]
    rw [n,bs] at write
    change some k=some copied at write
    obtain rfl := Option.some.inj write
    simp only [n,ite_true]
    exact .error .copyFault

end ProvableZdr.Llama2c.BuildTokenizer.VectorNull
