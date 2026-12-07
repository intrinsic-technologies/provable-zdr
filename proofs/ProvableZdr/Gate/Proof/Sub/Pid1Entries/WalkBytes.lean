import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkDef
import ProvableZdr.Gate.Proof.ReceiveWeightsWord
import ProvableZdr.Gate.Proof.ReceiveChunks

/-! # The read-section walk: bytes of the frame header

Arithmetic of the eight header bytes: the length word as the machine loads it (`little`), as the
monitor reads it (`Hpke.fromBE`), the byte swap between the two, the kind byte, and the header
`(ReadPart.body t n).lead` of an accepted frame. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86Proofs
open CallSetup Contracts.Wire Standards.SECG.ECC.Encoding

/-- A four-byte array is its four bytes. -/
theorem four_bytes (b : ByteArray) (size : b.size = 4) :
    ∃ b0 b1 b2 b3 : UInt8, b = ⟨#[b0, b1, b2, b3]⟩ := by
  obtain ⟨⟨l⟩⟩ := b
  rcases l with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, t⟩⟩⟩⟩⟩ <;>
    simp [ByteArray.size] at size
  exact ⟨b0, b1, b2, b3, rfl⟩

theorem little_four (b0 b1 b2 b3 : UInt8) :
    little ⟨#[b0, b1, b2, b3]⟩ =
      b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) := by
  simp [little, ByteArray.toList, ByteArray.toList.loop, ByteArray.size, ByteArray.get!]

theorem fromBE_four (b0 b1 b2 b3 : UInt8) :
    Hpke.fromBE ⟨#[b0, b1, b2, b3]⟩ =
      256 * (256 * (256 * b0.toNat + b1.toNat) + b2.toNat) + b3.toNat := by
  simp [Hpke.fromBE, octetsToNat]

theorem little_lt {b : ByteArray} (size : b.size = 4) : little b < 2 ^ 32 := by
  obtain ⟨b0, b1, b2, b3, rfl⟩ := four_bytes b size
  rw [little_four]
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  omega

theorem fromBE_lt {b : ByteArray} (size : b.size = 4) : Hpke.fromBE b < 2 ^ 32 := by
  obtain ⟨b0, b1, b2, b3, rfl⟩ := four_bytes b size
  rw [fromBE_four]
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  omega

/-- The length word is zero in one byte order exactly when it is in the other. -/
theorem fromBE_zero_iff {b : ByteArray} (size : b.size = 4) : Hpke.fromBE b = 0 ↔ little b = 0 := by
  obtain ⟨b0, b1, b2, b3, rfl⟩ := four_bytes b size
  rw [fromBE_four, little_four]
  omega

theorem littleBytes_little {b : ByteArray} (size : b.size = 4) : littleBytes 4 (little b) = b := by
  obtain ⟨b0, b1, b2, b3, rfl⟩ := four_bytes b size
  rw [Receive.littleBytes4_eq, little_four]
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  congr 2
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;> simp only [UInt8.toNat_ofNat'] <;> omega

/-- A 32-bit value from its four stored bytes. -/
theorem toNat_stored (v : BitVec 32) :
    v.toNat = (storedByte v 0).toNat + 256 * ((storedByte v 1).toNat +
      256 * ((storedByte v 2).toNat + 256 * (storedByte v 3).toNat)) := by
  have := v.isLt
  simp only [storedByte, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  omega

theorem stored_ofNat (x j : Nat) (small : x < 2 ^ 32) :
    (storedByte (BitVec.ofNat 32 x) j).toNat = x / 2 ^ (8 * j) % 256 := by
  simp only [storedByte, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small]

/-- `bswap` turns the loaded length word into the length the monitor reads. -/
theorem bswap_little {b : ByteArray} (size : b.size = 4) :
    bswapSpec (BitVec.ofNat 32 (little b)) = BitVec.ofNat 32 (Hpke.fromBE b) := by
  have lt := little_lt size
  have ltBE := fromBE_lt size
  obtain ⟨b0, b1, b2, b3, rfl⟩ := four_bytes b size
  apply BitVec.eq_of_toNat_eq
  have e0 : storedByte (bswapSpec (BitVec.ofNat 32 (little ⟨#[b0, b1, b2, b3]⟩))) 0 =
      storedByte (BitVec.ofNat 32 (little ⟨#[b0, b1, b2, b3]⟩)) 3 := storedByte_bswapSpec _ (by decide)
  have e1 : storedByte (bswapSpec (BitVec.ofNat 32 (little ⟨#[b0, b1, b2, b3]⟩))) 1 =
      storedByte (BitVec.ofNat 32 (little ⟨#[b0, b1, b2, b3]⟩)) 2 := storedByte_bswapSpec _ (by decide)
  have e2 : storedByte (bswapSpec (BitVec.ofNat 32 (little ⟨#[b0, b1, b2, b3]⟩))) 2 =
      storedByte (BitVec.ofNat 32 (little ⟨#[b0, b1, b2, b3]⟩)) 1 := storedByte_bswapSpec _ (by decide)
  have e3 : storedByte (bswapSpec (BitVec.ofNat 32 (little ⟨#[b0, b1, b2, b3]⟩))) 3 =
      storedByte (BitVec.ofNat 32 (little ⟨#[b0, b1, b2, b3]⟩)) 0 := storedByte_bswapSpec _ (by decide)
  rw [toNat_stored, e0, e1, e2, e3, stored_ofNat _ _ lt, stored_ofNat _ _ lt,
    stored_ofNat _ _ lt, stored_ofNat _ _ lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ltBE]
  rw [fromBE_four] at ltBE ⊢
  rw [little_four] at lt ⊢
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  simp only [Nat.reduceMul, Nat.reducePow, Nat.div_one]
  have d3 : (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) / 16777216 =
      b3.toNat := by omega
  have d2 : (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) / 65536 =
      b2.toNat + 256 * b3.toNat := by omega
  have d1 : (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) / 256 =
      b1.toNat + 256 * (b2.toNat + 256 * b3.toNat) := by omega
  rw [d3, d2, d1]
  have m3 : b3.toNat % 256 = b3.toNat := by omega
  have m2 : (b2.toNat + 256 * b3.toNat) % 256 = b2.toNat := by omega
  have m1 : (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) % 256 = b1.toNat := by omega
  have m0 : (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) % 256 = b0.toNat := by
    omega
  rw [m3, m2, m1, m0]
  clear d3 d2 d1 m3 m2 m1 m0 lt ltBE
  omega

/-- The 32-bit word at four bytes of gate memory. -/
theorem load32 {h : List Edge} {s : KernelState} {a : BitVec 64} {b : ByteArray}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (lo : 0x408000 ≤ a.toNat) (hi : a.toNat + 4 ≤ 0x554728) (size : b.size = 4)
    (stored : bytesAt s a.toNat b) : memLoad s.external a 32 = BitVec.ofNat 32 (little b) :=
  Receive.memLoad32_of_bytesAt_littleBytes4 m active lo hi (little_lt size)
    (by rw [littleBytes_little size]; exact stored)

/-- The byte at one address of gate memory. -/
theorem load8 {h : List Edge} {s : KernelState} {a : BitVec 64} {v : UInt8}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (lo : 0x408000 ≤ a.toNat) (hi : a.toNat < 0x554728)
    (stored : Control.gateByte s a.toNat = some v) :
    memLoad s.external a 8 = BitVec.ofNat 8 v.toNat := by
  have word := Receive.weights_bss_word_byte m active a (memLoad s.external a 8) rfl 0
    (by decide) (by omega) (by omega)
  rw [Nat.add_zero, stored] at word
  have eq : v = storedByte (memLoad s.external a 8) 0 := Option.some.inj word
  apply BitVec.eq_of_toNat_eq
  have := (memLoad s.external a 8).isLt
  rw [eq]
  simp only [storedByte, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  omega

/-! ### Reading back a store -/

private theorem selected_byte {s : KernelState} {a : BitVec 64} {v : UInt8}
    (active : Control.selected s) (read : Control.gateByte s a.toNat = some v) :
    memByte s.external a = v := by
  unfold Control.gateByte at read
  cases task : s.external.task? pid1 with
  | none => simp [task] at read
  | some t =>
    cases vm : s.external.space? t.space with
    | none => simp [task, vm] at read
    | some sp =>
      have chosen : LinuxUserProofs.Memory.space s.external = sp := by
        simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?,
          active.1, task, vm]
      cases user : AddressSpace.isUserAddress a.toNat with
      | false => simp [task, user] at read
      | true =>
        have bound : a.toNat < 2^47 - BackingStore.pageSize := of_decide_eq_true user
        rw [memByte_kernel _ _ (by unfold LinuxUserProofs.Memory.userLimit; omega), chosen]
        simp only [task, bind, Option.bind, vm, user, ↓reduceIte] at read
        unfold AddressSpace.readByte? at read
        unfold LinuxUserProofs.Memory.byte LinuxUserProofs.Memory.location
        cases res : sp.resolve a.toNat with
        | none => simp [res] at read
        | some loc =>
          rcases loc with ⟨m, p, o⟩
          simp only [Option.map_some]
          simp [res] at read
          exact read.2

private theorem byte_presence (s u : KernelState)
    (keep : u.external = {s.external with backing := u.external.backing}) (a : Nat) :
    (Control.gateByte u a).isSome = (Control.gateByte s a).isSome := by
  unfold Control.gateByte
  rw [keep]
  cases task : s.external.task? pid1 with
  | none => simp [KernelData.task?] at task ⊢; simp [task]
  | some t =>
    cases vm : s.external.space? t.space with
    | none => simp [KernelData.task?, KernelData.space?] at task vm ⊢; simp [task, vm]
    | some sp =>
      simp only [KernelData.task?] at task ⊢
      simp only [KernelData.space?] at vm ⊢
      simp only [task, vm, bind, Option.bind]
      split
      · unfold AddressSpace.readByte?
        cases r : sp.resolve a with
        | none => rfl
        | some cell =>
          rcases cell with ⟨mapping, page, off⟩
          by_cases ok : mapping.permissions.allows .read = true <;> simp [ok]
      · rfl

/-- A byte of a word a selected PID-1 instruction stored, read back in its target. -/
theorem stored_byte {h : List Edge} {s u : KernelState} (m : Control.MachineControl h s)
    (active : Control.selected s)
    (keep : u.external = {s.external with backing := u.external.backing})
    {a : BitVec 64} {n : Nat} {w : BitVec n} (word : memLoad u.external a n = w)
    {j : Nat} (bound : j < n / 8) (lo : 0x408000 ≤ a.toNat + j) (hi : a.toNat + j < 0x554728) :
    Control.gateByte u (a.toNat + j) = some (storedByte w j) := by
  obtain ⟨ref, _, _⟩ := m.user active
  have selU : Control.selected u := by
    unfold Control.selected
    rw [keep]
    exact active
  have present : (Control.gateByte u (a.toNat + j)).isSome = true := by
    rw [byte_presence s u keep]
    exact m.images.gateBssReadable (Option.get_mem ref.present) lo hi
  obtain ⟨v, byte⟩ := Option.isSome_iff_exists.mp present
  have index : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have actual := selected_byte (a := a + BitVec.ofNat 64 j) selU (index.symm ▸ byte)
  rw [← storedByte_memLoad u.external a j bound, word] at actual
  exact byte.trans (congrArg some actual.symm)

/-- A byte string from its bytes, in the target of a selected PID-1 instruction. -/
theorem bytesAt_seen {h : List Edge} {s u : KernelState} (m : Control.MachineControl h s)
    (active : Control.selected s)
    (keep : u.external = {s.external with backing := u.external.backing})
    {a : Nat} {b : ByteArray}
    (seen : ∀ i : Fin b.data.toList.length,
      Control.gateByte u (a + i.val) = some b.data.toList[i]) : bytesAt u a b := by
  obtain ⟨ref, _, sid⟩ := m.user active
  have task : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  obtain ⟨_, _, _, sp, _, vm, _⟩ := m.images.source
  have space : s.external.space? ref.task.space = some sp := by rw [sid]; exact vm
  refine Receive.bytesAt_of_observed_bytes (task := ref.task) (space := sp) ?_ ?_ seen
  · rw [keep]; exact task
  · rw [keep]; exact space

theorem stored_little (b0 b1 b2 b3 : UInt8) :
    storedByte (BitVec.ofNat 32 (little ⟨#[b0, b1, b2, b3]⟩)) 0 = b0 ∧
    storedByte (BitVec.ofNat 32 (little ⟨#[b0, b1, b2, b3]⟩)) 1 = b1 ∧
    storedByte (BitVec.ofNat 32 (little ⟨#[b0, b1, b2, b3]⟩)) 2 = b2 ∧
    storedByte (BitVec.ofNat 32 (little ⟨#[b0, b1, b2, b3]⟩)) 3 = b3 := by
  have lt := little_lt (b := ⟨#[b0, b1, b2, b3]⟩) rfl
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;> rw [stored_ofNat _ _ lt] <;>
    rw [little_four] at lt ⊢ <;> simp only [Nat.reduceMul, Nat.reducePow] <;> omega

/-- The length word a selected PID-1 instruction stored at `4(%rsp)`, as bytes of its target. -/
theorem word_stored {h : List Edge} {s u : KernelState} (m : Control.MachineControl h s)
    (active : Control.selected s)
    (keep : u.external = {s.external with backing := u.external.backing})
    {b : ByteArray} (size : b.size = 4)
    (word : memLoad u.external 0x44bfa4 32 = BitVec.ofNat 32 (little b)) : bytesAt u wordAt b := by
  obtain ⟨b0, b1, b2, b3, rfl⟩ := four_bytes b size
  obtain ⟨s0, s1, s2, s3⟩ := stored_little b0 b1 b2 b3
  apply bytesAt_seen m active keep
  rintro ⟨i, hi⟩
  have four : i < 4 := hi
  have byte := stored_byte m active keep word (j := i) (by omega)
    (by change 0x408000 ≤ 0x44bfa4 + i; omega) (by change 0x44bfa4 + i < 0x554728; omega)
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · rw [s0] at byte; exact byte
  · rw [s1] at byte; exact byte
  · rw [s2] at byte; exact byte
  · rw [s3] at byte; exact byte

/-! ### The header buffer -/

/-- An eight-byte array is its eight bytes. -/
theorem eight_bytes (b : ByteArray) (size : b.size = 8) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 : UInt8, b = ⟨#[a0, a1, a2, a3, a4, a5, a6, a7]⟩ := by
  obtain ⟨⟨l⟩⟩ := b
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ |
    ⟨a8, t⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp [ByteArray.size] at size
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩

theorem word_size {hdr : ByteArray} (size : hdr.size = 8) : (hdr.extract 4 8).size = 4 := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ := eight_bytes hdr size
  rfl

/-- The length word of the header buffer, as the machine loads it from `0xc(%rsp)`. -/
theorem header_word {h : List Edge} {s : KernelState} (m : Control.MachineControl h s)
    (active : Control.selected s) {hdr : ByteArray} (size : hdr.size = 8)
    (buffer : bytesAt s headerAt hdr) :
    memLoad s.external 0x44bfac 32 = BitVec.ofNat 32 (little (hdr.extract 4 8)) := by
  have wsize := word_size size
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ := eight_bytes hdr size
  refine load32 m active (by decide) (by decide) wsize ?_
  apply bytesAt_seen m active rfl
  rintro ⟨i, hi⟩
  have four : i < 4 := hi
  have byte := gateByte_of_bytesAt buffer ⟨4 + i, by change 4 + i < 8; omega⟩
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> exact byte

/-- The kind byte of the header buffer, as the machine loads it from `0xb(%rsp)`. -/
theorem header_kind {h : List Edge} {s : KernelState} (m : Control.MachineControl h s)
    (active : Control.selected s) {hdr : ByteArray} (size : hdr.size = 8)
    (buffer : bytesAt s headerAt hdr) :
    memLoad s.external 0x44bfab 8 = BitVec.ofNat 8 (kindOf hdr).toNat := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ := eight_bytes hdr size
  exact load8 m active (by decide) (by decide)
    (gateByte_of_bytesAt buffer ⟨3, by change 3 < 8; decide⟩)

/-! ### The header of an accepted frame -/

theorem be_four (n : Nat) : Hpke.be 4 n = ⟨#[UInt8.ofNat (n / 16777216 % 256),
    UInt8.ofNat (n / 65536 % 256), UInt8.ofNat (n / 256 % 256), UInt8.ofNat (n % 256)]⟩ := by
  unfold Hpke.be natToOctets
  have range : Array.range 4 = #[0, 1, 2, 3] := by decide
  rw [range]
  simp

theorem lead_eq (t : UInt8) (n : Nat) : (ReadPart.body t n).lead =
    ⟨#[0x5a, 0x47, 0x31, t, UInt8.ofNat (n / 16777216 % 256), UInt8.ofNat (n / 65536 % 256),
      UInt8.ofNat (n / 256 % 256), UInt8.ofNat (n % 256)]⟩ := by
  have magic : "ZG1".toUTF8 = ⟨#[0x5a, 0x47, 0x31]⟩ := by decide
  show "ZG1".toUTF8.push t ++ Hpke.be 4 n = _
  rw [be_four, magic]
  rfl

theorem lead_size (t : UInt8) (n : Nat) : (ReadPart.body t n).lead.size = 8 := by
  rw [lead_eq]; rfl

theorem lenOf_lead (t : UInt8) {n : Nat} (small : n < 2 ^ 32) :
    lenOf (ReadPart.body t n).lead = n := by
  rw [lead_eq]
  have cut : (ByteArray.mk #[0x5a, 0x47, 0x31, t, UInt8.ofNat (n / 16777216 % 256),
      UInt8.ofNat (n / 65536 % 256), UInt8.ofNat (n / 256 % 256), UInt8.ofNat (n % 256)]).extract 4 8 =
      ⟨#[UInt8.ofNat (n / 16777216 % 256), UInt8.ofNat (n / 65536 % 256),
        UInt8.ofNat (n / 256 % 256), UInt8.ofNat (n % 256)]⟩ := by
    rfl
  unfold lenOf
  rw [cut, fromBE_four]
  simp only [UInt8.toNat_ofNat']
  omega

end ProvableZdr.Gate.Proof.Pid1Entries
