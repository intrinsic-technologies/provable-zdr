import ProvableZdr.Llama2c.Game.Cuts
import LinuxUserProofs.VM.UserMemory

namespace ProvableZdr.Llama2c.Composition.CallLegs

open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM

private theorem prefixBytes (sp : AddressSpace) (backing : BackingStore) (a : Nat) (bs : List UInt8)
    (bound : a + bs.length ≤ AddressSpace.userAddressLimit)
    (read : ∀ i (hi : i < bs.length), sp.readByte? backing .read (a+i) = some bs[i]) :
    (sp.readPrefix backing .read a bs.length).bytes = bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons byte bs ih =>
    have user : AddressSpace.isUserAddress a = true := by
      simp only [AddressSpace.isUserAddress, decide_eq_true_eq]; simp at bound; omega
    have head := read 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at head
    simp only [List.length_cons, AddressSpace.readPrefix, user, Bool.not_true, Bool.false_eq_true,
      ite_false, head, List.cons.injEq, true_and]
    apply ih (a + 1) (by simp at bound; omega)
    intro i hi
    have tail := read (i+1) (by simp; omega)
    change _ = some bs[i] at tail
    rw [show a+1+i = a+(i+1) by omega]
    exact tail

/-- Read the exact little-endian value through the selected physical page
    table. Readable is sufficient for readPrefix; allocated backing is only
    needed for accessiblePrefix, a different observation. -/
theorem wordOfLoad {s : KernelState} {sp : AddressSpace} {a : BitVec 64} {n : Nat}
    (selected : s.external.currentSpace? = some sp) (rd : Readable s.external a n)
    (low : a.toNat + n ≤ AddressSpace.userAddressLimit) :
    Word s a n (memLoad s.external a (8*n)).toNat := by
  let bytes := (List.range n).map fun i => UInt8.ofNat ((memLoad s.external a (8*n)).toNat / 256^i)
  have len : bytes.length = n := by simp [bytes]
  refine ⟨sp, selected, ?_⟩
  change (sp.readPrefix s.external.backing .read a.toNat n).bytes = bytes
  rw [← len]
  apply prefixBytes _ _ _ _ (len ▸ low)
  intro i hi
  have inside : i < n := len ▸ hi
  have current : LinuxUserProofs.Memory.space s.external = sp := by simp [LinuxUserProofs.Memory.space, selected]
  obtain ⟨m, mapped, perm⟩ := rd.2 i inside
  rw [current] at mapped
  obtain ⟨page, backed⟩ := LinuxUserProofs.Memory.backed_of_page_permissions perm
  have allows : m.permissions.allows .read = true := by
    cases k : m.kind <;> cases fs : m.fileState <;>
      simpa [AddressSpace.Mapping.pagePermissions, backed, k, fs, Machine.Platform.access,
        AddressSpace.Permissions.allows, Bool.or_assoc] using perm
  have read : sp.readByte? s.external.backing .read (a.toNat + i) =
      some (sp.readByte s.external.backing (a.toNat+i)) := by
    simp [AddressSpace.readByte?, AddressSpace.readByte, AddressSpace.resolve, mapped, backed, allows]
  rw [read, Option.some.injEq]
  have addr := toNat_add_ofNat (n := n) rd.1 inside
  have small : (a + BitVec.ofNat 64 i).toNat < LinuxUserProofs.Memory.userLimit := by rw [addr]; have := rd.1; omega
  have digit := storedByte_memLoad s.external a (n := 8*n) i (by omega)
  rw [memByte_kernel _ _ small, addr, ← LinuxUserProofs.Memory.readByte_eq] at digit
  simp only [Machine.Platform.readByte, selected] at digit
  simp only [bytes, List.getElem_map, List.getElem_range]
  simpa only [storedByte, Nat.shiftRight_eq_div_pow, Nat.pow_mul, show 2^8 = 256 from rfl] using digit.symm

/-- The read-only projection of Read.ExitCells and Crt.FiniArray.Globals
    used for the shutdown word observation. FILE cursors remain in
    Read.StaticExitWindows and have no occurrence in ShutdownWords. -/
structure ExitReads (m : KernelData) : Prop where
  fini : Readable m 0x416fa8 8 ∧ memLoad m 0x416fa8 64 = 0x4014d0
  weak : Readable m 0x416fe0 8 ∧ memLoad m 0x416fe0 64 = 0
  lock : Readable m 0x417328 4 ∧ memLoad m 0x417328 32 = 0
  tid : Readable m 0x4180a8 4
  flag : Readable m 0x417320 1

/-- Select the five premises from Read.ExitCells and its FiniArray.Globals. Only the lock and
    callback require symbol resolution; the other addresses are linked constants. -/
theorem ExitReads.ofCells {m : KernelData} {lockAddr callback : BitVec 64}
    (lockAt : lockAddr = 0x417328) (callbackAt : callback = 0x4014d0)
    (array : Readable m 0x416fa8 8 ∧ memLoad m 0x416fa8 64 = callback)
    (weak : Readable m 0x416fe0 8 ∧ memLoad m 0x416fe0 64 = 0)
    (lockRead : Readable m lockAddr 4) (lockWord : memLoad m lockAddr 32 = 0)
    (tls : Readable m (0x418078 + 0x30) 4) (flag : Readable m 0x417320 1) : ExitReads m := by
  subst lockAddr
  exact ⟨⟨array.1, array.2.trans callbackAt⟩, weak, ⟨lockRead, lockWord⟩, tls, flag⟩

theorem shutdownWords (l : Launch)
    (atExit : ∀ s, AtPC l s 0x401040 → ExitReads s.external ∧
      memLoad s.external 0x4180a8 32 = BitVec.ofNat 32 l.tid.val ∧
      ∃ sp, s.external.currentSpace? = some sp) : ShutdownWords l := by
  intro s hs
  obtain ⟨cells, tid, sp, current⟩ := atExit s hs
  have fini := wordOfLoad current cells.fini.1 (by decide)
  have weak := wordOfLoad current cells.weak.1 (by decide)
  have lock := wordOfLoad current cells.lock.1 (by decide)
  have t := wordOfLoad current cells.tid (by decide)
  have flag := wordOfLoad current cells.flag (by decide)
  have small : l.tid.val < 2^32 := by
    have bound := l.ok.child.2.1
    unfold pidMaxLimit at bound
    omega
  refine ⟨?_, ?_, ?_, ?_, UInt8.ofBitVec (memLoad s.external 0x417320 8), ?_⟩
  · change Word s _ 8 (0x4014d0 : BitVec 64).toNat
    rwa [cells.fini.2] at fini
  · change Word s _ 8 (0 : BitVec 64).toNat
    rwa [cells.weak.2] at weak
  · change Word s _ 4 (0 : BitVec 32).toNat
    rwa [cells.lock.2] at lock
  · simpa only [tid, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] using t
  · exact flag

/-- Use the exact startup TLS word once and transport the same addressed load
    through the builder and cleanup byte frames. -/
theorem shutdownWordsOfFrame (l : Launch) (main : KernelData)
    (startup : memLoad main 0x4180a8 32 = BitVec.ofNat 32 l.tid.val)
    (atExit : ∀ s, AtPC l s 0x401040 → ExitReads s.external ∧
      memLoad s.external 0x4180a8 32 = memLoad main 0x4180a8 32 ∧
      ∃ sp, s.external.currentSpace? = some sp) : ShutdownWords l := by
  apply shutdownWords l
  intro s atPc
  obtain ⟨cells, kept, selected⟩ := atExit s atPc
  exact ⟨cells, kept.trans startup, selected⟩

end ProvableZdr.Llama2c.Composition.CallLegs
