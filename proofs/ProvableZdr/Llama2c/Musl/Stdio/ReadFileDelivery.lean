import ProvableZdr.Llama2c.Musl.Stdio.ReadFileCopy

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadFileVector
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Img ReadRequest

/-- The raw read(count - 1, FILE buffer) split is visible in the actual
process backing store, even for a short return ending in the first iovec.
File positions count bytes from the descriptor's original offset. -/
theorem delivery {c k buf sp size pages v out} (f : File c k) (result : Result f buf size pages v out)
    (direct : Destination k sp (word c.args 6) (directLength c))
    (buffer : Destination k sp buf 1024)
    (apart : Apart k (word c.args 6) (directLength c) buf 1024) :
    (∃ e : ReadError, v = e.toErrno.result ∧ out = k) ∨
    ∃ n copied, v = BitVec.ofNat 64 n ∧ n ≤ requested c ∧ n ≤ size-f.file.openFile.offset ∧
      (n = 0 → size ≤ f.file.openFile.offset) ∧
      out = copied.setOpenFileOffset f.file.entry.openFileId f.file.openFile (f.file.openFile.offset+n) ∧
      KeptBytes k copied [(word c.args 6,directLength c),(buf,1024)] ∧
      (∀ i < min (directLength c) n, memByte out (word c.args 6+BitVec.ofNat 64 i) =
        FileContents.byte pages k.backing (f.file.openFile.offset+i)) ∧
      ∀ i < n-directLength c, memByte out (buf+BitVec.ofNat 64 i) =
        FileContents.byte pages k.backing (f.file.openFile.offset+(directLength c+i)) := by
  cases result with
  | error e => exact .inl ⟨e,rfl,rfl⟩
  | copied n out req avail eof write =>
    let bs := fileSlice k.backing pages f.file.openFile.offset n
    have len : bs.length = n := fileSlice_length ..
    have cap : bs.length ≤ directLength c+1024 := len ▸ req
    obtain ⟨fr,left,right⟩ := scatter direct buffer apart cap write
    refine .inr ⟨n,out,rfl,req,avail,eof,rfl,fr,?_,?_⟩
    · intro i hi
      have bound : i < (bs.take (directLength c)).length := by rwa [List.length_take,len]
      have byte := left i bound
      change memByte out (word c.args 6+BitVec.ofNat 64 i) = _ at byte ⊢
      rw [List.getElem_take] at byte
      exact byte.trans (fileSlice_byte _ _ _ _ _ (by omega))
    · intro i hi
      have bound : i < (bs.drop (directLength c)).length := by rwa [List.length_drop,len]
      have byte := right i bound
      change memByte out (buf+BitVec.ofNat 64 i) = _ at byte ⊢
      rw [List.getElem_drop] at byte
      exact byte.trans (fileSlice_byte _ _ _ _ _ (by omega))

end ProvableZdr.Llama2c.Musl.Stdio.ReadFileVector
