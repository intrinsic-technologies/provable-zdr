import ProvableZdr.Llama2c.Musl.Stdio.ReadFileScalarBytes
import ProvableZdr.Llama2c.Musl.Stdio.SeekDispatch

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadFile
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Img
open ReadFileVector ReadRequest

abbrev kernelWrites (c : Call) (buf : Ptr) : List Range := [(word c.args 6,directLength c),(buf,1024)]

/-- One view of what reached process memory at either regular-file read
site. The original descriptor identifies the inode, offset and byte source. -/
inductive Data {c k} (f : File c k) (buf : Ptr) (size : Nat) (pages : Pages) : Ptr → KernelData → Prop
  | error (e : ReadError) : Data f buf size pages e.toErrno.result k
  | copied (n : Nat) (out : KernelData) (req : n ≤ requested c) (avail : n ≤ size-f.file.openFile.offset)
    (eof : n=0 → size ≤ f.file.openFile.offset) (frame : KeptBytes k out (kernelWrites c buf))
    (direct : ∀ i < min (directLength c) n, memByte out (word c.args 6+BitVec.ofNat 64 i) =
      FileContents.byte pages k.backing (f.file.openFile.offset+i))
    (buffer : ∀ i < n-directLength c, memByte out (buf+BitVec.ofNat 64 i) =
      FileContents.byte pages k.backing (f.file.openFile.offset+(directLength c+i))) :
    Data f buf size pages (BitVec.ofNat 64 n)
      (out.setOpenFileOffset f.file.entry.openFileId f.file.openFile (f.file.openFile.offset+n))

theorem Data.of_vector {c k buf sp size pages v out} (f : File c k) (result : ReadFileVector.Result f buf size pages v out)
    (left : Destination k sp (word c.args 6) (directLength c)) (right : Destination k sp buf 1024)
    (apart : Apart k (word c.args 6) (directLength c) buf 1024) : Data f buf size pages v out := by
  rcases delivery f result left right apart with ⟨e,rfl,rfl⟩|⟨n,mid,rfl,req,avail,zero,rfl,fr,l,r⟩
  · exact .error e
  · exact .copied _ _ req avail zero fr l r

theorem Data.of_scalar {c k buf size pages v out} (f : File c k) (result : ReadFileScalar.Result f buf size pages v out)
    (one : word c.args 2 = 1) : Data f buf size pages v out := by
  have len : directLength c = 0 := by unfold directLength; rw [one]; rfl
  cases result with
  | error e => exact .error e
  | copied n out cap avail eof data =>
    refine Data.copied n out ?_ avail eof ((KeptBytes.refl k [(word c.args 6,directLength c)]).trans data.frame) ?_ ?_
    · unfold requested; rwa [len,Nat.zero_add]
    · simp [len]
    · simpa only [len,Nat.sub_zero,Nat.zero_add] using data.bytes

theorem Data.current {c k buf size pages v out} {f : File c k} (d : Data f buf size pages v out) : out.current = k.current := by
  cases d with
  | error => rfl
  | copied _ _ _ _ _ fr _ _ => obtain ⟨_,rfl⟩ := fr.eq; rfl

/-- A regular-file read only advances the selected file description and
    writes backing bytes. Every armed timer contributes the same count. -/
theorem Data.armedCount_eq {c k buf size pages v out} {f : File c k}
    (d : Data f buf size pages v out) : armedCount out = armedCount k := by
  cases d with
  | error => rfl
  | copied n mid _ _ _ fr _ _ =>
    obtain ⟨b,rfl⟩ := fr.eq
    exact armedCount_setOpenFileOffset _ _ _ _ (show ({k with backing:=b} : KernelData).openFiles.openFiles.get? _ =
      some f.file.openFile from f.file.openFilePresent) (by simp only [isArmed,f.file.targetIsFile])

theorem Data.unarmed {c k buf size pages v out} {f : File c k} (d : Data f buf size pages v out) (h : NoArmedTimer k) :
    NoArmedTimer out :=
  noArmedTimer_of_armedCount (d.armedCount_eq.trans (armedCount_eq_zero h))

theorem Data.frame {c k buf size pages v out} {f : File c k} (d : Data f buf size pages v out) :
    ∃ mid, KeptBytes k mid (kernelWrites c buf) ∧ out.currentSpace?=mid.currentSpace? ∧ out.backing=mid.backing := by
  cases d with
  | error => exact ⟨k,KeptBytes.refl _ _,rfl,rfl⟩
  | copied _ mid _ _ _ fr _ _ => exact ⟨mid,fr,rfl,rfl⟩

end ProvableZdr.Llama2c.Musl.Stdio.ReadFile
