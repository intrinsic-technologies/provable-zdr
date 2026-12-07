import ProvableZdr.Llama2c.Musl.Stdio.ReadFileBytes
import ProvableZdr.Llama2c.Musl.Stdio.KernelCopyFrame

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadFileVector
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Img ReadRequest

/-- The modeled read destinations are ordinary writable user pages. The
same address-space facts remain valid after a kernel copy into them. -/
structure Destination (k : KernelData) (sp : AddressSpace) (p : Ptr) (n : Nat) : Prop where
  selected : k.currentSpace? = some sp
  writable : Writable code k p n
  nofile : NoFilePages sp p.toNat n
  allocated : ∀ a page off, Memory.location sp a = some (page,off) → page < k.backing.nextPage
  injective : AllInjective k

theorem Destination.move {k m W sp p n} (w : Destination k sp p n) (fr : KeptBytes k m W) :
    Destination m sp p n := by
  obtain ⟨b,eq⟩ := fr.eq
  exact ⟨by rw [eq]; exact w.selected,fr.writable w.writable,w.nofile,fun a pg off loc =>
    fr.nextPage ▸ w.allocated a pg off loc,w.injective.of_space fr.space⟩

structure Copied (k m : KernelData) (p : Ptr) (n : Nat) (bytes : List UInt8) : Prop where
  frame : KeptBytes k m [(p,n)]
  bytes : ∀ i (hi : i < bytes.length), memByte m (p+BitVec.ofNat 64 i) = bytes[i]

theorem Copied.nil (k : KernelData) (p : Ptr) (n : Nat) : Copied k k p n [] :=
  ⟨KeptBytes.refl _ _,by intro i hi; contradiction⟩

/-- Read back every byte that a successful kernel copy writes, including a
copy crossing a page boundary, and frame the rest of the physical store. -/
theorem Destination.copy {k sp p n bytes out} (w : Destination k sp p n) (fits : bytes.length ≤ n)
    (copy : k.copyToUser p.toNat bytes = some out) : Copied k out p n bytes := by
  have selected := w.selected
  cases task : k.currentTask? with
  | none => simp [KernelData.currentSpace?,task] at selected
  | some t =>
    have space : k.space? t.space = some sp := by simpa [KernelData.currentSpace?,task] using selected
    rw [copyToUser_of_noFile task space (w.nofile.sub (Nat.le_refl _) (Nat.add_le_add_left fits _))] at copy
    cases stored : sp.writeBytes k.backing p.toNat bytes with
    | none => simp [stored] at copy
    | some backing =>
      simp only [stored,Option.map_some,Option.some.injEq] at copy
      subst out
      have frame := copyFrame selected w.writable.1 fits stored
      have view : Memory.space k = sp := congrArg (fun o : Option AddressSpace => o.getD {}) selected
      have contents := byte_writeBytes_self stored
      have data : ∀ i (hi : i < bytes.length), Memory.byte sp backing (p.toNat+i) = bytes[i] := by
        apply contents
        · intro i hi
          obtain ⟨mp,mapped,perm⟩ := w.writable.2.1 i (by omega)
          obtain ⟨page,backed⟩ := Memory.backed_of_page_permissions perm
          have loc := Memory.location_of_mapping _ _ _ _ mapped backed
          rw [view] at loc
          exact ⟨_,_,loc,w.allocated _ _ _ loc⟩
        · intro i hi j hj ne cell left right
          apply w.injective (p.toNat+i) (p.toNat+j) trivial trivial (by omega) cell
          · rwa [view]
          · rwa [view]
      refine ⟨frame,?_⟩
      intro i hi
      have addr := toNat_add_ofNat w.writable.1 (show i < n by omega)
      rw [memByte_kernel _ _ (by have := w.writable.1; omega),frame.space,view,addr]
      exact data i hi

/-- Execute the second (and last) iovec copy. The kernel skips it when
the first vector consumed the whole slice. -/
theorem Destination.last {k sp p n bytes out} (w : Destination k sp p n) (fits : bytes.length ≤ n)
    (copy : writeIovecBytes k [⟨p.toNat,n⟩] bytes = some out) : Copied k out p n bytes := by
  cases bytes with
  | nil => change some k = some out at copy; cases copy; exact Copied.nil ..
  | cons head tail =>
    simp only [writeIovecBytes,List.take_of_length_le fits] at copy
    cases ran : k.copyToUser p.toNat (head::tail) with
    | none => simp [ran] at copy
    | some m =>
      simp only [ran] at copy
      cases copy; exact w.copy fits ran

/-- The first iovec receives the prefix and the second receives the
remaining bytes in order. Both copies preserve unrelated backing cells. -/
theorem scatter {k out sp p q n m} {bytes : List UInt8} (l : Destination k sp p n) (r : Destination k sp q m)
    (apart : Apart k p n q m) (fits : bytes.length ≤ n+m)
    (write : writeIovecBytes k [⟨p.toNat,n⟩,⟨q.toNat,m⟩] bytes = some out) :
    KeptBytes k out [(p,n),(q,m)] ∧
    (∀ i (hi : i < (bytes.take n).length), memByte out (p+BitVec.ofNat 64 i) = (bytes.take n)[i]) ∧
    (∀ i (hi : i < (bytes.drop n).length), memByte out (q+BitVec.ofNat 64 i) = (bytes.drop n)[i]) := by
  cases bytes with
  | nil =>
    change some k = some out at write
    cases write; exact ⟨KeptBytes.refl _ _,by simp,by simp⟩
  | cons head tail =>
    let data := head::tail
    change (k.copyToUser p.toNat (data.take n) >>= fun mid =>
      writeIovecBytes mid [⟨q.toNat,m⟩] (data.drop n)) = some out at write
    cases first : k.copyToUser p.toNat (data.take n) with
    | none => simp [first] at write
    | some mid =>
      simp only [first] at write
      have left := l.copy (bytes:=data.take n) (by rw [List.length_take]; exact Nat.min_le_left ..) first
      have right := (r.move left.frame).last (bytes:=data.drop n) (by simp [data] at fits ⊢; omega) write
      refine ⟨left.frame.trans right.frame,?_,right.bytes⟩
      intro i hi
      have within : i < (data.take n).length := hi
      have extent : (data.take n).length ≤ n := by rw [List.length_take]; exact Nat.min_le_left ..
      have addr := toNat_add_ofNat l.writable.1 (show i < n by omega)
      apply Eq.trans _ (left.bytes i within)
      apply right.frame.bytes _ (by have := l.writable.1; omega)
      intro w hw
      obtain rfl := List.mem_singleton.mp hw
      apply Apart.of_space' left.frame.space
      exact (apart.symm.sub l.writable.1 (by omega) (by omega)).symm

end ProvableZdr.Llama2c.Musl.Stdio.ReadFileVector
