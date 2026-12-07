import ProvableZdr.Gate.Contracts.Receive.LoadMemcpy

/-! # Symbolic execution engine for the LOAD receive site

Provides a sound, kernel-checkable symbolic stepper over `loadTable` (`LoadOp`) that tracks:
* 16 GPRs (`SymRegs`: unknown, 64-bit constant, or 8 symbolic bytes),
* sparse memory cells (`List (Nat × SymByte)` where `SymByte` is unknown, literal `UInt8`, or a
  byte index into one of the 15 `ByteArray` buffers in `LoadEnv`),
* the zero flag `ZF : Option Bool`.

Every single-instruction step (`SymState.step`) checks BSS bounds for all memory accesses,
advances registers/memory/ZF, and reports any written BSS range `(addr, width)`.
`SymBlock.step` lifts this to arbitrary slices of `loadTable` checked by `decide +kernel`,
preserving every `Control.gateByte` outside the block's declared `writeBounds` and preserving
`callStack` and `nsmRequests`. -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open LinuxUserProofs.Platform LinuxUser.Machine Loader Elf CryptoBridge
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift CallSetup

/-! ### Bit-level and BSS-byte helper lemmas -/

theorem bss_word_byte_of_tables {h s u} (m : Control.MachineControl h s)
    (active : Control.selected s) (ktab : KernelTables s u)
    (a : BitVec 64) {n : Nat} (word : BitVec n)
    (read : memLoad u.external a n = word) (i : Nat) (bound : i < n / 8)
    (lo : 0x408000 ≤ a.toNat + i) (hi : a.toNat + i < 0x554728) :
    Control.gateByte u (a.toNat + i) = some (storedByte word i) := by
  obtain ⟨ref, _, sid⟩ := m.user active
  have htS : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  obtain ⟨_, _, _, sp, _, vm, _⟩ := m.images.source
  have hspS : s.external.space? ref.task.space = some sp := by rw [sid]; exact vm
  have htkEq : u.external.tasks = s.external.tasks := ktab.project KernelData.tasks (fun _ _ => rfl)
  have hspEq : u.external.spaces = s.external.spaces := ktab.project KernelData.spaces (fun _ _ => rfl)
  have hcurEq : u.external.current = s.external.current := ktab.project KernelData.current (fun _ _ => rfl)
  have htU : u.external.task? pid1 = some ref.task := by simpa only [KernelData.task?, htkEq] using htS
  have hspU : u.external.space? ref.task.space = some sp := by simpa only [KernelData.space?, hspEq] using hspS
  have hcurU : u.external.current = some pid1 := hcurEq.trans active.1
  have hchosenU : LinuxUserProofs.Memory.space u.external = sp := by
    simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?, hcurU, htU, hspU]
  have huser : AddressSpace.isUserAddress (a.toNat + i) = true := by
    unfold AddressSpace.isUserAddress AddressSpace.userAddressLimit BackingStore.pageSize
    exact decide_eq_true (by omega)
  have hreadS := m.images.gateBssReadable htS lo hi
  obtain ⟨vS, hvS⟩ := Option.isSome_iff_exists.mp hreadS
  simp only [Control.gateByte, htS, hspS, huser, bind, Option.bind, ↓reduceIte] at hvS
  unfold AddressSpace.readByte? at hvS
  cases hres : sp.resolve (a.toNat + i) with
  | none => simp [hres] at hvS
  | some tup =>
    rcases tup with ⟨mp, pg, off⟩
    simp only [hres, bind, Option.bind] at hvS
    have hallow : mp.permissions.allows .read = true := by
      split at hvS
      · assumption
      · cases hvS
    have hidx : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hmb : memByte u.external (a + BitVec.ofNat 64 i) = u.external.backing.read pg off := by
      rw [memByte_kernel u.external (a + BitVec.ofNat 64 i) (by unfold LinuxUserProofs.Memory.userLimit; omega)]
      simp only [LinuxUserProofs.Memory.byte, LinuxUserProofs.Memory.location, hchosenU, hidx, hres, Option.map_some]
    have hsb : storedByte word i = u.external.backing.read pg off := by
      rw [← read, storedByte_memLoad u.external a i bound, hmb]
    simp only [Control.gateByte, htU, hspU, huser, bind, Option.bind, ↓reduceIte,
      AddressSpace.readByte?, hres, hallow, hsb]

theorem gateByte_read_eq_storedByte {h : List Edge} {s : KernelState}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (a : BitVec 64) {n : Nat} (i : Nat) (bound : i < n / 8)
    (lo : 0x408000 ≤ a.toNat + i) (hi : a.toNat + i < 0x554728) {b : UInt8}
    (hb : Control.gateByte s (a.toNat + i) = some b) :
    storedByte (memLoad s.external a n) i = b := by
  have h1 := weights_bss_word_byte m active a (memLoad s.external a n) rfl i bound lo hi
  exact Option.some.inj (h1.symm.trans hb)

theorem gateByte_outside_writes {h : List Edge} {s u : KernelState} (m : Control.MachineControl h s)
    (active : Control.selected s) {ws : List Write}
    (extEq : u.external = (applyWrites s ws).external)
    {a : Nat} (away : ∀ x ∈ ws.flatMap writeBytes, x.1 ≠ a) :
    Control.gateByte u a = Control.gateByte s a :=
  gateByte_applyByteStores_outside m active (extEq.trans (applyWrites_byteStores s ws)) away

theorem gateByte_outside_noMem {s u : KernelState} {ws : List Write}
    (extEq : u.external = (applyWrites s ws).external)
    (hflat : ws.flatMap writeBytes = []) :
    u.external = s.external := by
  have h1 := extEq.trans (applyWrites_byteStores s ws)
  rw [hflat] at h1
  exact h1

theorem gateByte_outside_single_mem {h s u} (m : Control.MachineControl h s)
    (active : Control.selected s) {n : Nat} {addr : BitVec 64} {val : BitVec n}
    (extEq : u.external = (applyWrites s [⟨(Operand.mem addr : Operand n), val⟩]).external)
    (fit : addr.toNat + n / 8 < 2 ^ 64)
    {a : Nat} (out : a < addr.toNat ∨ addr.toNat + n / 8 ≤ a) :
    Control.gateByte u a = Control.gateByte s a := by
  apply gateByte_outside_writes m active extEq
  intro x hx
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, writeBytes,
    List.mem_map, List.mem_range] at hx
  rcases hx with ⟨j, hj, rfl⟩
  dsimp only
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

def packBytes64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : BitVec 64 :=
  BitVec.ofNat 64 (
    b0.toNat +
    b1.toNat * 256 +
    b2.toNat * 65536 +
    b3.toNat * 16777216 +
    b4.toNat * 4294967296 +
    b5.toNat * 1099511627776 +
    b6.toNat * 281474976710656 +
    b7.toNat * 72057594037927936)

theorem storedByte_eq_div_mod {n : Nat} (v : BitVec n) (k : Nat) :
    (storedByte v k).toNat = (v.toNat / 2 ^ (8 * k)) % 256 := by
  simp [storedByte, Nat.shiftRight_eq_div_pow]

theorem eq_packBytes64 {v : BitVec 64} {b0 b1 b2 b3 b4 b5 b6 b7 : UInt8}
    (h0 : storedByte v 0 = b0) (h1 : storedByte v 1 = b1)
    (h2 : storedByte v 2 = b2) (h3 : storedByte v 3 = b3)
    (h4 : storedByte v 4 = b4) (h5 : storedByte v 5 = b5)
    (h6 : storedByte v 6 = b6) (h7 : storedByte v 7 = b7) :
    v = packBytes64 b0 b1 b2 b3 b4 b5 b6 b7 := by
  apply BitVec.eq_of_toNat_eq
  have hv : v.toNat < 2 ^ 64 := v.isLt
  have e0 : b0.toNat = v.toNat % 256 := by rw [← h0, storedByte_eq_div_mod]; simp
  have e1 : b1.toNat = (v.toNat / 256) % 256 := by rw [← h1, storedByte_eq_div_mod]
  have e2 : b2.toNat = (v.toNat / 65536) % 256 := by rw [← h2, storedByte_eq_div_mod]
  have e3 : b3.toNat = (v.toNat / 16777216) % 256 := by rw [← h3, storedByte_eq_div_mod]
  have e4 : b4.toNat = (v.toNat / 4294967296) % 256 := by rw [← h4, storedByte_eq_div_mod]
  have e5 : b5.toNat = (v.toNat / 1099511627776) % 256 := by rw [← h5, storedByte_eq_div_mod]
  have e6 : b6.toNat = (v.toNat / 281474976710656) % 256 := by rw [← h6, storedByte_eq_div_mod]
  have e7 : b7.toNat = (v.toNat / 72057594037927936) % 256 := by rw [← h7, storedByte_eq_div_mod]
  unfold packBytes64
  rw [BitVec.toNat_ofNat, e0, e1, e2, e3, e4, e5, e6, e7]
  omega

theorem storedByte_setWidth64_of_32 (x : BitVec 32) (k : Nat) :
    storedByte (x.setWidth 64) k = if k < 4 then storedByte x k else 0 := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (storedByte (x.setWidth 64) k).toNat = (if k < 4 then storedByte x k else 0).toNat
  rw [storedByte_eq_div_mod, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
  split
  · next hk => rw [storedByte_eq_div_mod]
  · next hk =>
    have hge : 4 ≤ k := Nat.le_of_not_lt hk
    have hpow : 2 ^ 32 ≤ 2 ^ (8 * k) := Nat.pow_le_pow_right (by decide) (by omega)
    have hlt : x.toNat < 2 ^ (8 * k) := Nat.lt_of_lt_of_le x.isLt hpow
    rw [Nat.div_eq_of_lt hlt]
    rfl

theorem storedByte_setWidth64_of_8 (x : BitVec 8) (k : Nat) :
    storedByte (x.setWidth 64) k = if k = 0 then UInt8.ofNat x.toNat else 0 := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (storedByte (x.setWidth 64) k).toNat = (if k = 0 then UInt8.ofNat x.toNat else 0).toNat
  rw [storedByte_eq_div_mod, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
  split
  · next hk => subst hk; simp [Nat.mod_eq_of_lt x.isLt]
  · next hk =>
    have hpow : 2 ^ 8 ≤ 2 ^ (8 * k) := Nat.pow_le_pow_right (by decide) (by omega)
    have hlt : x.toNat < 2 ^ (8 * k) := Nat.lt_of_lt_of_le x.isLt hpow
    rw [Nat.div_eq_of_lt hlt]
    rfl

theorem storedByte_setWidth32_of_64 (x : BitVec 64) (k : Nat) (hk : k < 4) :
    storedByte (x.setWidth 32) k = storedByte x k := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (storedByte (x.setWidth 32) k).toNat = (storedByte x k).toNat
  rw [storedByte_eq_div_mod, storedByte_eq_div_mod, BitVec.toNat_setWidth]
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> omega

theorem storedByte_setWidth8_of_64 (x : BitVec 64) :
    storedByte (x.setWidth 8) 0 = storedByte x 0 := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (storedByte (x.setWidth 8) 0).toNat = (storedByte x 0).toNat
  rw [storedByte_eq_div_mod, storedByte_eq_div_mod, BitVec.toNat_setWidth]
  simp

theorem storedByte_zero_eq_setWidth8 (x : BitVec 64) :
    (storedByte x 0).toBitVec = x.setWidth 8 := by
  apply BitVec.eq_of_toNat_eq
  change (storedByte x 0).toNat = (x.setWidth 8).toNat
  rw [storedByte_eq_div_mod, BitVec.toNat_setWidth]
  simp

theorem storedByte_mergeGPR8 (v : BitVec 8) (old : BitVec 64) (k : Nat) :
    storedByte (mergeGPR 8 v old) k = if k = 0 then UInt8.ofNat v.toNat else storedByte old k := by
  have hval : (mergeGPR 8 v old).toNat = (old.toNat / 256) * 256 + v.toNat := by
    simp only [mergeGPR, show (8 : Nat) ≠ 32 by decide, ↓reduceIte, X86.Runtime.setSlice,
      show (8 : Nat) ≠ 0 by decide, Nat.zero_add, Nat.shiftLeft_zero, Nat.pow_zero, Nat.mod_one]
    rw [BitVec.toNat_ofNat]
    have hhi : (old.toNat >>> 8) <<< 8 = (old.toNat / 256) * 256 := by
      rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    rw [hhi]
    have hor0 : ((old.toNat / 256) * 256 ||| 0) = (old.toNat / 256) * 256 := Nat.or_zero _
    rw [hor0]
    have hdisj : ((old.toNat / 256) * 256 ||| v.toNat) = (old.toNat / 256) * 256 + v.toNat := by
      have hv : v.toNat < 256 := v.isLt
      have h1 : ∀ a b, b < 2 ^ 8 → (a <<< 8 ||| b) = a * 256 + b := by
        intro a b hb
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_or, Nat.testBit_shiftLeft]
        by_cases hi : i < 8
        · have hge : ¬ (8 ≤ i) := by omega
          simp only [decide_eq_false hge, Bool.false_and, Bool.false_or]
          have hmul : (a * 256 + b) / 2 ^ i % 2 = b / 2 ^ i % 2 := by
            have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          simp only [Nat.testBit_eq_decide_div_mod_eq, hmul]
        · have hge : 8 ≤ i := by omega
          have hblt : b < 2 ^ i := Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hge)
          have hb0 : b.testBit i = false := by
            simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hblt]
          simp only [decide_eq_true hge, Bool.true_and, hb0, Bool.or_false]
          have hdiv : (a * 256 + b) / 2 ^ i = a / 2 ^ (i - 8) := by
            have hi' : 2 ^ i = 256 * 2 ^ (i - 8) := by
              calc 2 ^ i = 2 ^ (8 + (i - 8)) := by rw [Nat.add_sub_of_le hge]
                _ = 2 ^ 8 * 2 ^ (i - 8) := Nat.pow_add 2 8 (i - 8)
                _ = 256 * 2 ^ (i - 8) := rfl
            rw [hi', ← Nat.div_div_eq_div_mul, show (a * 256 + b) / 256 = a by omega]
          simp only [Nat.testBit_eq_decide_div_mod_eq, hdiv]
      have htmp := h1 (old.toNat / 256) v.toNat hv
      rwa [Nat.shiftLeft_eq] at htmp
    rw [hdisj]
    have hold : old.toNat < 2 ^ 64 := old.isLt
    have hv : v.toNat < 256 := v.isLt
    exact Nat.mod_eq_of_lt (by omega)
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (storedByte (mergeGPR 8 v old) k).toNat = (if k = 0 then UInt8.ofNat v.toNat else storedByte old k).toNat
  rw [storedByte_eq_div_mod, hval]
  split
  · next hk =>
    subst hk
    have hv : v.toNat < 256 := v.isLt
    simp
    omega
  · next hk =>
    rw [storedByte_eq_div_mod]
    have hpow : 2 ^ (8 * k) = 256 * 2 ^ (8 * (k - 1)) := by
      have : 8 * k = 8 + 8 * (k - 1) := by omega
      rw [this, Nat.pow_add]
    have hv : v.toNat < 256 := v.isLt
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      show (old.toNat / 256 * 256 + v.toNat) / 256 = old.toNat / 256 by omega]

theorem bitVec32_eq_zero_iff_bytes (v : BitVec 32) :
    (v == 0) = (storedByte v 0 == 0 && storedByte v 1 == 0 && storedByte v 2 == 0 && storedByte v 3 == 0) := by
  have hv : v.toNat < 2 ^ 32 := v.isLt
  have h0 : (storedByte v 0).toNat = v.toNat % 256 := by rw [storedByte_eq_div_mod]; simp
  have h1 : (storedByte v 1).toNat = (v.toNat / 256) % 256 := by rw [storedByte_eq_div_mod]
  have h2 : (storedByte v 2).toNat = (v.toNat / 65536) % 256 := by rw [storedByte_eq_div_mod]
  have h3 : (storedByte v 3).toNat = (v.toNat / 16777216) % 256 := by rw [storedByte_eq_div_mod]
  cases h : (v == 0)
  · simp only [beq_eq_false_iff_ne] at h
    have hne : v.toNat ≠ 0 := fun hz => h (BitVec.eq_of_toNat_eq hz)
    symm
    by_cases z0 : storedByte v 0 = 0
    · by_cases z1 : storedByte v 1 = 0
      · by_cases z2 : storedByte v 2 = 0
        · by_cases z3 : storedByte v 3 = 0
          · exfalso
            have e0 : (storedByte v 0).toNat = 0 := congrArg UInt8.toNat z0
            have e1 : (storedByte v 1).toNat = 0 := congrArg UInt8.toNat z1
            have e2 : (storedByte v 2).toNat = 0 := congrArg UInt8.toNat z2
            have e3 : (storedByte v 3).toNat = 0 := congrArg UInt8.toNat z3
            omega
          · simp [z3]
        · simp [z2]
      · simp [z1]
    · simp [z0]
  · simp only [beq_iff_eq] at h
    subst h
    decide

theorem cmpSpec_zf {n : Nat} (a b : BitVec n) : (cmpSpec a b).ZF = (a == b) := by
  unfold cmpSpec subSpec
  cases h : (a == b)
  · simp only [beq_eq_false_iff_ne] at h
    have hne : a - b ≠ 0#n := fun hz => by
      have h1 : a - b + b = 0#n + b := congrArg (· + b) hz
      rw [BitVec.sub_add_cancel, BitVec.zero_add] at h1
      exact h h1
    simp [hne]
  · simp only [beq_iff_eq] at h
    subst h
    simp [BitVec.sub_self]

/-! ### `LoadEnv`, `SymByte`, `SymReg`, `SymRegs`, `SymState` -/

inductive BufId where
  | key | body | dh | pkR | eae | shared | psk | info | secret | gcmKey | nonce | exp | kw | req | rep
  deriving DecidableEq

structure LoadEnv where
  key    : ByteArray
  body   : ByteArray
  dh     : ByteArray
  pkR    : ByteArray
  eae    : ByteArray
  shared : ByteArray
  psk    : ByteArray
  info   : ByteArray
  secret : ByteArray
  gcmKey : ByteArray
  nonce  : ByteArray
  exp    : ByteArray
  kw     : ByteArray
  req    : ByteArray
  rep    : ByteArray

def LoadEnv.buf (env : LoadEnv) : BufId → ByteArray
  | .key    => env.key
  | .body   => env.body
  | .dh     => env.dh
  | .pkR    => env.pkR
  | .eae    => env.eae
  | .shared => env.shared
  | .psk    => env.psk
  | .info   => env.info
  | .secret => env.secret
  | .gcmKey => env.gcmKey
  | .nonce  => env.nonce
  | .exp    => env.exp
  | .kw     => env.kw
  | .req    => env.req
  | .rep    => env.rep

inductive SymByte where
  | unk
  | lit (b : UInt8)
  | buf (id : BufId) (idx : Nat)
  deriving DecidableEq

def SymByte.ByteHolds (env : LoadEnv) (actual : UInt8) : SymByte → Prop
  | .unk => True
  | .lit b => actual = b
  | .buf id idx => (env.buf id).data[idx]? = some actual

def SymByte.MemHolds (env : LoadEnv) (s : KernelState) (a : Nat) : SymByte → Prop
  | .unk => True
  | .lit b => Control.gateByte s a = some b
  | .buf id idx => ∃ b, (env.buf id).data[idx]? = some b ∧ Control.gateByte s a = some b

theorem SymByte.MemHolds.of_byte {env : LoadEnv} {s : KernelState} {a : Nat} {sb : SymByte} {actual : UInt8}
    (hb : sb.ByteHolds env actual) (hg : Control.gateByte s a = some actual) :
    sb.MemHolds env s a := by
  cases sb with
  | unk => trivial
  | lit b => rw [hb] at hg; exact hg
  | buf id idx => exact ⟨actual, hb, hg⟩

theorem SymByte.MemHolds.of_gateByte_eq {env : LoadEnv} {s u : KernelState} {a : Nat} {sb : SymByte}
    (hm : sb.MemHolds env s a) (heq : Control.gateByte u a = Control.gateByte s a) :
    sb.MemHolds env u a := by
  cases sb with
  | unk => trivial
  | lit b => unfold SymByte.MemHolds at hm ⊢; rw [heq]; exact hm
  | buf id idx => obtain ⟨b, h1, h2⟩ := hm; exact ⟨b, h1, heq.trans h2⟩

inductive SymReg where
  | unk
  | const64 (v : BitVec 64)
  | bytes8 (b0 b1 b2 b3 b4 b5 b6 b7 : SymByte)
  deriving DecidableEq

def SymReg.byte : SymReg → Nat → SymByte
  | .unk, _ => .unk
  | .const64 v, k => .lit (storedByte v k)
  | .bytes8 b0 b1 b2 b3 b4 b5 b6 b7, k =>
    match k with
    | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
    | 4 => b4 | 5 => b5 | 6 => b6 | 7 => b7
    | _ => .unk

def SymReg.ofBytes (b0 b1 b2 b3 b4 b5 b6 b7 : SymByte) : SymReg :=
  match b0, b1, b2, b3, b4, b5, b6, b7 with
  | .lit v0, .lit v1, .lit v2, .lit v3, .lit v4, .lit v5, .lit v6, .lit v7 =>
    .const64 (packBytes64 v0 v1 v2 v3 v4 v5 v6 v7)
  | _, _, _, _, _, _, _, _ => .bytes8 b0 b1 b2 b3 b4 b5 b6 b7

def SymReg.Holds (env : LoadEnv) (actual : BitVec 64) : SymReg → Prop
  | .unk => True
  | .const64 v => actual = v
  | .bytes8 b0 b1 b2 b3 b4 b5 b6 b7 =>
    b0.ByteHolds env (storedByte actual 0) ∧
    b1.ByteHolds env (storedByte actual 1) ∧
    b2.ByteHolds env (storedByte actual 2) ∧
    b3.ByteHolds env (storedByte actual 3) ∧
    b4.ByteHolds env (storedByte actual 4) ∧
    b5.ByteHolds env (storedByte actual 5) ∧
    b6.ByteHolds env (storedByte actual 6) ∧
    b7.ByteHolds env (storedByte actual 7)

theorem SymReg.Holds.byte {env : LoadEnv} {actual : BitVec 64} {r : SymReg} (hr : r.Holds env actual) (k : Nat) (hk : k < 8) :
    (r.byte k).ByteHolds env (storedByte actual k) := by
  cases r with
  | unk => trivial
  | const64 v =>
    change storedByte actual k = storedByte v k
    rw [hr]
  | bytes8 b0 b1 b2 b3 b4 b5 b6 b7 =>
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hr.1
    · exact hr.2.1
    · exact hr.2.2.1
    · exact hr.2.2.2.1
    · exact hr.2.2.2.2.1
    · exact hr.2.2.2.2.2.1
    · exact hr.2.2.2.2.2.2.1
    · exact hr.2.2.2.2.2.2.2

theorem SymReg.Holds.of_bytes {env : LoadEnv} {actual : BitVec 64} {b0 b1 b2 b3 b4 b5 b6 b7 : SymByte}
    (h0 : b0.ByteHolds env (storedByte actual 0))
    (h1 : b1.ByteHolds env (storedByte actual 1))
    (h2 : b2.ByteHolds env (storedByte actual 2))
    (h3 : b3.ByteHolds env (storedByte actual 3))
    (h4 : b4.ByteHolds env (storedByte actual 4))
    (h5 : b5.ByteHolds env (storedByte actual 5))
    (h6 : b6.ByteHolds env (storedByte actual 6))
    (h7 : b7.ByteHolds env (storedByte actual 7)) :
    (SymReg.ofBytes b0 b1 b2 b3 b4 b5 b6 b7).Holds env actual := by
  unfold SymReg.ofBytes
  split
  · exact eq_packBytes64 h0 h1 h2 h3 h4 h5 h6 h7
  · exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

def SymReg.setLow8 (r : SymReg) (b : SymByte) : SymReg :=
  SymReg.ofBytes b (r.byte 1) (r.byte 2) (r.byte 3) (r.byte 4) (r.byte 5) (r.byte 6) (r.byte 7)

theorem SymReg.Holds.setLow8 {env : LoadEnv} {old : BitVec 64} {v : BitVec 8} {r : SymReg} {b : SymByte}
    (hr : r.Holds env old) (hb : b.ByteHolds env (UInt8.ofNat v.toNat)) :
    (r.setLow8 b).Holds env (mergeGPR 8 v old) := by
  apply SymReg.Holds.of_bytes
  · rw [storedByte_mergeGPR8]; exact hb
  · rw [storedByte_mergeGPR8]; exact hr.byte 1 (by decide)
  · rw [storedByte_mergeGPR8]; exact hr.byte 2 (by decide)
  · rw [storedByte_mergeGPR8]; exact hr.byte 3 (by decide)
  · rw [storedByte_mergeGPR8]; exact hr.byte 4 (by decide)
  · rw [storedByte_mergeGPR8]; exact hr.byte 5 (by decide)
  · rw [storedByte_mergeGPR8]; exact hr.byte 6 (by decide)
  · rw [storedByte_mergeGPR8]; exact hr.byte 7 (by decide)

def SymReg.zext32 (r : SymReg) : SymReg :=
  SymReg.ofBytes (r.byte 0) (r.byte 1) (r.byte 2) (r.byte 3)
    (.lit 0) (.lit 0) (.lit 0) (.lit 0)

theorem SymReg.Holds.zext32 {env : LoadEnv} {old : BitVec 64} {r : SymReg} (hr : r.Holds env old) :
    r.zext32.Holds env ((old.setWidth 32).setWidth 64) := by
  apply SymReg.Holds.of_bytes
  · rw [storedByte_setWidth64_of_32, storedByte_setWidth32_of_64 _ _ (by decide)]; exact hr.byte 0 (by decide)
  · rw [storedByte_setWidth64_of_32, storedByte_setWidth32_of_64 _ _ (by decide)]; exact hr.byte 1 (by decide)
  · rw [storedByte_setWidth64_of_32, storedByte_setWidth32_of_64 _ _ (by decide)]; exact hr.byte 2 (by decide)
  · rw [storedByte_setWidth64_of_32, storedByte_setWidth32_of_64 _ _ (by decide)]; exact hr.byte 3 (by decide)
  · rw [storedByte_setWidth64_of_32]; rfl
  · rw [storedByte_setWidth64_of_32]; rfl
  · rw [storedByte_setWidth64_of_32]; rfl
  · rw [storedByte_setWidth64_of_32]; rfl

structure SymRegs where
  r0  : SymReg := .unk
  r1  : SymReg := .unk
  r2  : SymReg := .unk
  r3  : SymReg := .unk
  r4  : SymReg := .unk
  r5  : SymReg := .unk
  r6  : SymReg := .unk
  r7  : SymReg := .unk
  r8  : SymReg := .unk
  r9  : SymReg := .unk
  r10 : SymReg := .unk
  r11 : SymReg := .unk
  r12 : SymReg := .unk
  r13 : SymReg := .unk
  r14 : SymReg := .unk
  r15 : SymReg := .unk
  deriving DecidableEq

def SymRegs.get (rs : SymRegs) : Nat → SymReg
  | 0 => rs.r0   | 1 => rs.r1   | 2 => rs.r2   | 3 => rs.r3
  | 4 => rs.r4   | 5 => rs.r5   | 6 => rs.r6   | 7 => rs.r7
  | 8 => rs.r8   | 9 => rs.r9   | 10 => rs.r10 | 11 => rs.r11
  | 12 => rs.r12 | 13 => rs.r13 | 14 => rs.r14 | 15 => rs.r15
  | _ => .unk

def SymRegs.set (rs : SymRegs) (k : Nat) (v : SymReg) : SymRegs :=
  match k with
  | 0 => { rs with r0 := v }   | 1 => { rs with r1 := v }
  | 2 => { rs with r2 := v }   | 3 => { rs with r3 := v }
  | 4 => { rs with r4 := v }   | 5 => { rs with r5 := v }
  | 6 => { rs with r6 := v }   | 7 => { rs with r7 := v }
  | 8 => { rs with r8 := v }   | 9 => { rs with r9 := v }
  | 10 => { rs with r10 := v } | 11 => { rs with r11 := v }
  | 12 => { rs with r12 := v } | 13 => { rs with r13 := v }
  | 14 => { rs with r14 := v } | 15 => { rs with r15 := v }
  | _ => rs

theorem SymRegs.get_set_same (rs : SymRegs) (k : Nat) (hk : k < 16) (v : SymReg) :
    (rs.set k v).get k = v := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
         k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem SymRegs.get_set_ne (rs : SymRegs) (k j : Nat) (hk : k < 16) (hj : j < 16) (hne : j ≠ k) (v : SymReg) :
    (rs.set k v).get j = rs.get j := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
         k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
         j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
  rcases ‹k = 0 ∨ _› with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases ‹j = 0 ∨ _› with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | exact (hne rfl).elim | rfl

def SymRegs.Holds (env : LoadEnv) (s : KernelState) (rs : SymRegs) : Prop :=
  ∀ r : Fin 16, (rs.get r.val).Holds env (s.GPR[r.val])

theorem gprIndex_ofNat (r : Fin 16) : (gprIndex (BitVec.ofNat 5 r.val)).val = r.val := by
  have h : ∀ k : Fin 16, (gprIndex (BitVec.ofNat 5 k.val)).val = k.val := by decide
  exact h r

theorem gprIndex_lt16_val (r : BitVec 5) (hr : r.toNat < 16) : (gprIndex r).val = r.toNat := by
  have h : ∀ x : BitVec 5, x.toNat < 16 → (gprIndex x).val = x.toNat := by decide
  exact h r hr

theorem gpr_val_eq_fin (s : KernelState) (r : BitVec 5) (hr : r.toNat < 16) :
    (Operand.reg r : Operand 64).read s = s.GPR[r.toNat]'(by omega) := by
  have hi : (gprIndex r).val = r.toNat := gprIndex_lt16_val r hr
  change s.GPR[(gprIndex r).val] = s.GPR[r.toNat]'(by omega)
  simp only [hi]

theorem gprNumber_lt16 (b : BitVec 1) (r : BitVec 3) : (gprNumber 0 b r).toNat < 16 := by
  have h : ∀ (x : BitVec 1) (y : BitVec 3), (gprNumber 0 x y).toNat < 16 := by decide
  exact h b r

theorem gprNumber_eq_reg (r : BitVec 5) (_hr : r.toNat < 16) (j : Fin 16) (hne : j.val ≠ r.toNat) :
    BitVec.ofNat 5 j.val ≠ r := by
  intro heq
  have := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  exact hne this

theorem agrees_gpr_of_ne {s u : KernelState} {cs : List Component}
    (ag : AgreesExcept cs s u) (j : Fin 16)
    (hnot : Component.reg (BitVec.ofNat 5 j.val) ∉ cs) :
    u.GPR[j.val] = s.GPR[j.val] := by
  have h := ag.agree (.reg (BitVec.ofNat 5 j.val)) hnot rfl
  change u.GPR[gprIndex (BitVec.ofNat 5 j.val)] = s.GPR[gprIndex (BitVec.ofNat 5 j.val)] at h
  have hi : (gprIndex (BitVec.ofNat 5 j.val)).val = j.val := gprIndex_ofNat j
  have heq : gprIndex (BitVec.ofNat 5 j.val) = ⟨j.val, by omega⟩ := Fin.ext hi
  simpa [heq] using h

theorem SymRegs.Holds.set_of_effect {env : LoadEnv} {s u : KernelState} {rs : SymRegs} {dst : BitVec 5}
    {cs : List Component} {val : BitVec 64} {sym : SymReg}
    (hrs : rs.Holds env s) (hdst : dst.toNat < 16)
    (hwrite : (Operand.reg dst : Operand 64).read u = val)
    (hsym : sym.Holds env val)
    (ag : AgreesExcept cs s u)
    (honly : ∀ j : Fin 16, j.val ≠ dst.toNat → Component.reg (BitVec.ofNat 5 j.val) ∉ cs) :
    (rs.set dst.toNat sym).Holds env u := by
  intro j
  by_cases hj : j.val = dst.toNat
  · have hget : (rs.set dst.toNat sym).get j.val = sym := by
      rw [hj, SymRegs.get_set_same _ _ hdst]
    rw [hget]
    rw [gpr_val_eq_fin u dst hdst] at hwrite
    have heq : u.GPR[j.val]'(by omega) = val := by simpa [hj] using hwrite
    rw [heq]; exact hsym
  · rw [SymRegs.get_set_ne _ _ _ hdst j.isLt hj]
    rw [agrees_gpr_of_ne ag j (honly j hj)]
    exact hrs j

theorem SymRegs.Holds.pres_of_effect {env : LoadEnv} {s u : KernelState} {rs : SymRegs} {cs : List Component}
    (hrs : rs.Holds env s) (ag : AgreesExcept cs s u)
    (hnone : ∀ j : Fin 16, Component.reg (BitVec.ofNat 5 j.val) ∉ cs) :
    rs.Holds env u := by
  intro j
  rw [agrees_gpr_of_ne ag j (hnone j)]
  exact hrs j

/-! ### Sparse memory map `SymMem` and `SymState` -/

abbrev SymMem := List (Nat × SymByte)

def SymMem.get (m : SymMem) (a : Nat) : SymByte :=
  match m.find? (fun p => p.1 == a) with
  | some p => p.2
  | none => .unk

def SymMem.eraseRange (m : SymMem) (lo w : Nat) : SymMem :=
  m.filter (fun p => decide (p.1 < lo) || decide (lo + w ≤ p.1))

def SymMem.putBytes (m : SymMem) (lo : Nat) (bs : List SymByte) (track : Bool) : SymMem :=
  let m' := m.eraseRange lo bs.length
  if !track then m'
  else
    let rec ins (idx : Nat) : List SymByte → SymMem → SymMem
      | [], acc => acc
      | .unk :: rest, acc => ins (idx + 1) rest acc
      | b :: rest, acc => ins (idx + 1) rest ((lo + idx, b) :: acc)
    ins 0 bs m'

def SymMem.Holds (env : LoadEnv) (s : KernelState) (m : SymMem) : Prop :=
  ∀ p ∈ m, p.2.MemHolds env s p.1

theorem SymMem.Holds.get {env : LoadEnv} {s : KernelState} {m : SymMem} (hm : m.Holds env s) (a : Nat) :
    (m.get a).MemHolds env s a := by
  unfold SymMem.get
  cases h : m.find? (fun p => p.1 == a) with
  | none => trivial
  | some p =>
    have hmem : p ∈ m := List.mem_of_find?_eq_some h
    have hpred : (p.1 == a) = true := List.find?_some (p := fun q : Nat × SymByte => q.1 == a) h
    have heq : p.1 = a := beq_iff_eq.mp hpred
    rw [← heq]
    exact hm p hmem

theorem SymMem.Holds.eraseRange_of_outside {env : LoadEnv} {s u : KernelState} {m : SymMem} {lo w : Nat}
    (hm : m.Holds env s)
    (hout : ∀ a, a < lo ∨ lo + w ≤ a → Control.gateByte u a = Control.gateByte s a) :
    (m.eraseRange lo w).Holds env u := by
  intro p hp
  simp only [SymMem.eraseRange, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq] at hp
  exact (hm p hp.1).of_gateByte_eq (hout p.1 hp.2)

theorem SymMem.Holds.putBytes {env : LoadEnv} {s u : KernelState} {m : SymMem} {lo : Nat} {bs : List SymByte} {track : Bool}
    (hm : m.Holds env s)
    (hout : ∀ a, a < lo ∨ lo + bs.length ≤ a → Control.gateByte u a = Control.gateByte s a)
    (hnew : ∀ (k : Nat) (hk : k < bs.length), (bs[k]'hk).MemHolds env u (lo + k)) :
    (m.putBytes lo bs track).Holds env u := by
  unfold SymMem.putBytes
  have hbase : (m.eraseRange lo bs.length).Holds env u := hm.eraseRange_of_outside hout
  cases track with
  | false => exact hbase
  | true =>
    dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have go : ∀ (idx : Nat) (rest : List SymByte) (acc : SymMem),
        acc.Holds env u →
        (∀ (j : Nat) (hj : j < rest.length), (rest[j]'hj).MemHolds env u (lo + (idx + j))) →
        (SymMem.putBytes.ins lo idx rest acc).Holds env u := by
      intro idx rest
      induction rest generalizing idx with
      | nil => intro acc hacc _; exact hacc
      | cons b rest ih =>
        intro acc hacc hrest
        cases b with
        | unk =>
          apply ih (idx + 1) acc hacc
          intro j hj
          have h := hrest (j + 1) (by simp; omega)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
        | lit v =>
          apply ih (idx + 1) ((lo + idx, .lit v) :: acc)
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · have h0 := hrest 0 (by simp)
              simp only [Nat.add_zero, List.getElem_cons_zero] at h0
              exact h0
            · exact hacc p hp'
          · intro j hj
            have h := hrest (j + 1) (by simp; omega)
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
        | buf id i =>
          apply ih (idx + 1) ((lo + idx, .buf id i) :: acc)
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · have h0 := hrest 0 (by simp)
              simp only [Nat.add_zero, List.getElem_cons_zero] at h0
              exact h0
            · exact hacc p hp'
          · intro j hj
            have h := hrest (j + 1) (by simp; omega)
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    exact go 0 bs _ hbase (fun j hj => by simpa using hnew j hj)

structure SymState where
  regs : SymRegs
  mem  : SymMem
  zf   : Option Bool
  deriving DecidableEq

def zfHolds (s : KernelState) (zf : Option Bool) : Prop :=
  ∀ b, zf = some b → (StatusFlags.ofRFLAGS s.RFLAGS).ZF = b

def SymState.Holds (env : LoadEnv) (s : KernelState) (st : SymState) : Prop :=
  st.regs.Holds env s ∧ st.mem.Holds env s ∧ zfHolds s st.zf

/-! ### Computable symbolic address evaluation & single-step function -/

def evalDisp64 : Disp → BitVec 64
  | .none => 0
  | .d8 d => d.signExtend 64
  | .d32 d => d.signExtend 64

def evalAddrMode (rs : SymRegs) (am : AddrMode) (nextPC : BitVec 64) : Option (BitVec 64) :=
  match am with
  | .rip d => some (nextPC + d.signExtend 64)
  | .base b d =>
    match rs.get b.toNat with
    | .const64 bv => some (bv + evalDisp64 d)
    | _ => none
  | .sib b idx sc d =>
    match rs.get b.toNat with
    | .const64 bv =>
      match idx with
      | none => some (bv + evalDisp64 d)
      | some ir =>
        match rs.get ir.toNat with
        | .const64 iv => some (bv + (iv <<< sc.toNat) + evalDisp64 d)
        | _ => none
    | _ => none
  | .abs _ _ _ => none

theorem evalDisp64_eq (d : Disp) : evalDisp64 d = d.value := by
  cases d <;> rfl

theorem evalAddrMode_sound {env : LoadEnv} {s : KernelState} {rs : SymRegs} {am : AddrMode} {nextPC a : BitVec 64}
    (hrs : rs.Holds env s) (heval : evalAddrMode rs am nextPC = some a) :
    am.addr s nextPC = a := by
  cases am with
  | rip d =>
    simp only [evalAddrMode, Option.some.injEq] at heval
    simpa [AddrMode.addr] using heval
  | base b d =>
    simp only [evalAddrMode] at heval
    have hb : b.toNat < 16 := b.isLt
    cases hget : rs.get b.toNat with
    | unk => rw [hget] at heval; cases heval
    | bytes8 _ _ _ _ _ _ _ _ => rw [hget] at heval; cases heval
    | const64 bv =>
      rw [hget] at heval; dsimp only at heval
      have hbv := hrs ⟨b.toNat, hb⟩
      rw [hget] at hbv
      change s.GPR[b.toNat]'(by omega) = bv at hbv
      have hread : (Operand.reg (b.setWidth 5) : Operand 64).read s = bv := by
        have hlt : (b.setWidth 5).toNat < 16 := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hb
        rw [gpr_val_eq_fin s (b.setWidth 5) hlt]
        have hnat : (b.setWidth 5).toNat = b.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
        simpa [hnat] using hbv
      simp only [Option.some.injEq] at heval
      rw [← heval, evalDisp64_eq]
      change (Operand.reg (b.setWidth 5) : Operand 64).read s + d.value = bv + d.value
      rw [hread]
  | sib b idx sc d =>
    simp only [evalAddrMode] at heval
    have hb : b.toNat < 16 := b.isLt
    cases hget : rs.get b.toNat with
    | unk => rw [hget] at heval; cases heval
    | bytes8 _ _ _ _ _ _ _ _ => rw [hget] at heval; cases heval
    | const64 bv =>
      rw [hget] at heval; dsimp only at heval
      have hbv := hrs ⟨b.toNat, hb⟩
      rw [hget] at hbv
      change s.GPR[b.toNat]'(by omega) = bv at hbv
      have hread : (Operand.reg (b.setWidth 5) : Operand 64).read s = bv := by
        have hlt : (b.setWidth 5).toNat < 16 := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hb
        rw [gpr_val_eq_fin s (b.setWidth 5) hlt]
        have hnat : (b.setWidth 5).toNat = b.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
        simpa [hnat] using hbv
      cases idx with
      | none =>
        simp only [Option.some.injEq] at heval
        rw [← heval, evalDisp64_eq]
        change (Operand.reg (b.setWidth 5) : Operand 64).read s + d.value = bv + d.value
        rw [hread]
      | some ir =>
        dsimp only at heval
        have hir : ir.toNat < 16 := ir.isLt
        cases higet : rs.get ir.toNat with
        | unk => rw [higet] at heval; cases heval
        | bytes8 _ _ _ _ _ _ _ _ => rw [higet] at heval; cases heval
        | const64 iv =>
          rw [higet] at heval; dsimp only at heval
          have hiv := hrs ⟨ir.toNat, hir⟩
          rw [higet] at hiv
          change s.GPR[ir.toNat]'(by omega) = iv at hiv
          have hiread : (Operand.reg (ir.setWidth 5) : Operand 64).read s = iv := by
            have hlt : (ir.setWidth 5).toNat < 16 := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hir
            rw [gpr_val_eq_fin s (ir.setWidth 5) hlt]
            have hnat : (ir.setWidth 5).toNat = ir.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
            simpa [hnat] using hiv
          simp only [Option.some.injEq] at heval
          rw [← heval, evalDisp64_eq]
          change (Operand.reg (b.setWidth 5) : Operand 64).read s +
            ((Operand.reg (ir.setWidth 5) : Operand 64).read s <<< sc.toNat) + d.value = _
          rw [hread, hiread]
  | abs _ _ _ => simp [evalAddrMode] at heval

def inBssB (a : BitVec 64) (w : Nat) : Bool :=
  decide (0x408000 ≤ a.toNat) && decide (a.toNat + w ≤ 0x554728)

def litBytesOf {n : Nat} (v : BitVec n) (w : Nat) : List SymByte :=
  (List.range w).map (fun k => .lit (storedByte v k))

def regBytes (r : SymReg) (w : Nat) : List SymByte :=
  (List.range w).map (fun k => r.byte k)

def SymState.step (pc : Nat) (op : LoadOp) (trackMem : Bool) (st : SymState) :
    Option (SymState × Option (Nat × Nat)) :=
  let p : BitVec 64 := BitVec.ofNat 64 pc
  let nxt : BitVec 64 := p + BitVec.ofNat 64 op.bytes.length
  match op with
  | .movM8Imm8 am imm =>
    match evalAddrMode st.regs am nxt with
    | some a => if inBssB a 1 then
        some ({ st with mem := st.mem.putBytes a.toNat (litBytesOf imm 1) trackMem }, some (a.toNat, 1))
      else none
    | none => none
  | .movM16Imm16 am imm =>
    match evalAddrMode st.regs am nxt with
    | some a => if inBssB a 2 then
        some ({ st with mem := st.mem.putBytes a.toNat (litBytesOf imm 2) trackMem }, some (a.toNat, 2))
      else none
    | none => none
  | .movM32Imm32 am imm =>
    match evalAddrMode st.regs am nxt with
    | some a => if inBssB a 4 then
        some ({ st with mem := st.mem.putBytes a.toNat (litBytesOf imm 4) trackMem }, some (a.toNat, 4))
      else none
    | none => none
  | .movM64Imm32 _ am imm =>
    match evalAddrMode st.regs am nxt with
    | some a => if inBssB a 8 then
        some ({ st with mem := st.mem.putBytes a.toNat (litBytesOf (imm.signExtend 64) 8) trackMem }, some (a.toNat, 8))
      else none
    | none => none
  | .movM8R8 reg am =>
    match evalAddrMode st.regs am nxt with
    | some a => if inBssB a 1 then
        let src := (gprNumber 0 0 reg).toNat
        some ({ st with mem := st.mem.putBytes a.toNat [st.regs.get src |>.byte 0] trackMem }, some (a.toNat, 1))
      else none
    | none => none
  | .movM8R8Rex rex reg am =>
    match evalAddrMode st.regs am nxt with
    | some a => if inBssB a 1 then
        let src := (gprNumber 0 (rexR rex.toBitVec) reg).toNat
        some ({ st with mem := st.mem.putBytes a.toNat [st.regs.get src |>.byte 0] trackMem }, some (a.toNat, 1))
      else none
    | none => none
  | .movM32R32 reg am =>
    match evalAddrMode st.regs am nxt with
    | some a => if inBssB a 4 then
        let src := (gprNumber 0 0 reg).toNat
        some ({ st with mem := st.mem.putBytes a.toNat (regBytes (st.regs.get src) 4) trackMem }, some (a.toNat, 4))
      else none
    | none => none
  | .movM64R64 rex reg am =>
    match evalAddrMode st.regs am nxt with
    | some a => if inBssB a 8 then
        let src := (gprNumber 0 (rexR rex.toBitVec) reg).toNat
        some ({ st with mem := st.mem.putBytes a.toNat (regBytes (st.regs.get src) 8) trackMem }, some (a.toNat, 8))
      else none
    | none => none
  | .movR64M64 rex reg am =>
    match evalAddrMode st.regs am nxt with
    | some a => if inBssB a 8 then
        let dst := (gprNumber 0 (rexR rex.toBitVec) reg).toNat
        let v := SymReg.ofBytes (st.mem.get a.toNat) (st.mem.get (a.toNat + 1))
          (st.mem.get (a.toNat + 2)) (st.mem.get (a.toNat + 3))
          (st.mem.get (a.toNat + 4)) (st.mem.get (a.toNat + 5))
          (st.mem.get (a.toNat + 6)) (st.mem.get (a.toNat + 7))
        some ({ st with regs := st.regs.set dst v }, none)
      else none
    | none => none
  | .movR32M32 reg am =>
    match evalAddrMode st.regs am nxt with
    | some a => if inBssB a 4 then
        let dst := (gprNumber 0 0 reg).toNat
        let v := SymReg.ofBytes (st.mem.get a.toNat) (st.mem.get (a.toNat + 1))
          (st.mem.get (a.toNat + 2)) (st.mem.get (a.toNat + 3))
          (.lit 0) (.lit 0) (.lit 0) (.lit 0)
        some ({ st with regs := st.regs.set dst v }, none)
      else none
    | none => none
  | .movzxR32M8 reg am =>
    match evalAddrMode st.regs am nxt with
    | some a => if inBssB a 1 then
        let dst := (gprNumber 0 0 reg).toNat
        let v := SymReg.ofBytes (st.mem.get a.toNat)
          (.lit 0) (.lit 0) (.lit 0) (.lit 0) (.lit 0) (.lit 0) (.lit 0)
        some ({ st with regs := st.regs.set dst v }, none)
      else none
    | none => none
  | .movzxR32M8Rex rex reg am =>
    match evalAddrMode st.regs am nxt with
    | some a => if inBssB a 1 then
        let dst := (gprNumber 0 (rexR rex.toBitVec) reg).toNat
        let v := SymReg.ofBytes (st.mem.get a.toNat)
          (.lit 0) (.lit 0) (.lit 0) (.lit 0) (.lit 0) (.lit 0) (.lit 0)
        some ({ st with regs := st.regs.set dst v }, none)
      else none
    | none => none
  | .leaR64 rex reg am =>
    match evalAddrMode st.regs am nxt with
    | some a =>
      let dst := (gprNumber 0 (rexR rex.toBitVec) reg).toNat
      some ({ st with regs := st.regs.set dst (.const64 a) }, none)
    | none => none
  | .movR64Imm32 rex modrm imm =>
    let dst := (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)).toNat
    some ({ st with regs := st.regs.set dst (.const64 (imm.signExtend 64)) }, none)
  | .movR32Imm32 op imm =>
    let dst := (gprNumber 0 0 (opcodeReg op)).toNat
    some ({ st with regs := st.regs.set dst (.const64 (imm.setWidth 64)) }, none)
  | .movR32Imm32Rex rex op imm =>
    let dst := (gprNumber 0 (rexB rex.toBitVec) (opcodeReg op)).toNat
    some ({ st with regs := st.regs.set dst (.const64 (imm.setWidth 64)) }, none)
  | .movR8Imm8 op imm =>
    let dst := (gprNumber 0 0 (opcodeReg op)).toNat
    some ({ st with regs := st.regs.set dst ((st.regs.get dst).setLow8 (.lit (UInt8.ofNat imm.toNat))) }, none)
  | .movR8Imm8Rex rex op imm =>
    let dst := (gprNumber 0 (rexB rex.toBitVec) (opcodeReg op)).toNat
    some ({ st with regs := st.regs.set dst ((st.regs.get dst).setLow8 (.lit (UInt8.ofNat imm.toNat))) }, none)
  | .movR64R64 rex modrm =>
    let dst := (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)).toNat
    let src := (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)).toNat
    some ({ st with regs := st.regs.set dst (st.regs.get src) }, none)
  | .movR32R32Rex rex modrm =>
    let dst := (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)).toNat
    let src := (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)).toNat
    some ({ st with regs := st.regs.set dst (st.regs.get src).zext32 }, none)
  | .xorR32R32 modrm =>
    let dst := gprNumber 0 0 (modrmRm modrm)
    let src := gprNumber 0 0 (modrmReg modrm)
    if dst == src then
      some ({ st with regs := st.regs.set dst.toNat (.const64 0), zf := some true }, none)
    else none
  | .xorR32R32Rex rex modrm =>
    let dst := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
    let src := gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)
    if dst == src then
      some ({ st with regs := st.regs.set dst.toNat (.const64 0), zf := some true }, none)
    else none
  | .testR32R32 modrm =>
    let dst := gprNumber 0 0 (modrmRm modrm)
    let src := gprNumber 0 0 (modrmReg modrm)
    if dst == src then
      let r := st.regs.get dst.toNat
      let zf' := match r.byte 0, r.byte 1, r.byte 2, r.byte 3 with
        | .lit b0, .lit b1, .lit b2, .lit b3 => some (b0 == 0 && b1 == 0 && b2 == 0 && b3 == 0)
        | _, _, _, _ => none
      some ({ st with zf := zf' }, none)
    else none
  | .testR64R64 rex modrm =>
    let dst := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
    let src := gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)
    if dst == src then
      let zf' := match st.regs.get dst.toNat with
        | .const64 v => some (v == 0)
        | _ => none
      some ({ st with zf := zf' }, none)
    else none
  | .testR8R8 modrm =>
    let dst := gprNumber 0 0 (modrmRm modrm)
    let src := gprNumber 0 0 (modrmReg modrm)
    if dst == src then
      let zf' := match (st.regs.get dst.toNat).byte 0 with
        | .lit b => some (b == 0)
        | _ => none
      some ({ st with zf := zf' }, none)
    else none
  | .testR8R8Rex rex modrm =>
    let dst := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
    let src := gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)
    if dst == src then
      let zf' := match (st.regs.get dst.toNat).byte 0 with
        | .lit b => some (b == 0)
        | _ => none
      some ({ st with zf := zf' }, none)
    else none
  | .setccR8 cc modrm =>
    let dst := (gprNumber 0 0 (modrmRm modrm)).toNat
    if cc == 5 then
      match st.zf with
      | some z =>
        let b : UInt8 := if !z then 1 else 0
        some ({ st with regs := st.regs.set dst ((st.regs.get dst).setLow8 (.lit b)) }, none)
      | none =>
        some ({ st with regs := st.regs.set dst ((st.regs.get dst).setLow8 .unk) }, none)
    else none
  | .setccR8Rex cc rex modrm =>
    let dst := (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)).toNat
    if cc == 5 then
      match st.zf with
      | some z =>
        let b : UInt8 := if !z then 1 else 0
        some ({ st with regs := st.regs.set dst ((st.regs.get dst).setLow8 (.lit b)) }, none)
      | none =>
        some ({ st with regs := st.regs.set dst ((st.regs.get dst).setLow8 .unk) }, none)
    else none
  | .orR8R8 modrm =>
    let dst := (gprNumber 0 0 (modrmRm modrm)).toNat
    let src := (gprNumber 0 0 (modrmReg modrm)).toNat
    match (st.regs.get dst).byte 0, (st.regs.get src).byte 0 with
    | .lit b1, .lit b2 =>
      let res := b1 ||| b2
      some ({ st with regs := st.regs.set dst ((st.regs.get dst).setLow8 (.lit res)), zf := some (res == 0) }, none)
    | _, _ =>
      some ({ st with regs := st.regs.set dst ((st.regs.get dst).setLow8 .unk), zf := none }, none)
  | .orR8R8Rex rex modrm =>
    let dst := (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)).toNat
    let src := (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)).toNat
    match (st.regs.get dst).byte 0, (st.regs.get src).byte 0 with
    | .lit b1, .lit b2 =>
      let res := b1 ||| b2
      some ({ st with regs := st.regs.set dst ((st.regs.get dst).setLow8 (.lit res)), zf := some (res == 0) }, none)
    | _, _ =>
      some ({ st with regs := st.regs.set dst ((st.regs.get dst).setLow8 .unk), zf := none }, none)
  | .cmpM8Imm8 am imm =>
    match evalAddrMode st.regs am nxt with
    | some a => if inBssB a 1 then
        let zf' := match st.mem.get a.toNat with
          | .lit b => some (b == imm)
          | _ => none
        some ({ st with zf := zf' }, none)
      else none
    | none => none
  | .cmpM64Imm8 _ am imm =>
    match evalAddrMode st.regs am nxt with
    | some a => if inBssB a 8 then
        let zf' := match st.mem.get a.toNat, st.mem.get (a.toNat + 1),
            st.mem.get (a.toNat + 2), st.mem.get (a.toNat + 3),
            st.mem.get (a.toNat + 4), st.mem.get (a.toNat + 5),
            st.mem.get (a.toNat + 6), st.mem.get (a.toNat + 7) with
          | .lit b0, .lit b1, .lit b2, .lit b3, .lit b4, .lit b5, .lit b6, .lit b7 =>
            some (packBytes64 b0 b1 b2 b3 b4 b5 b6 b7 == imm.signExtend 64)
          | _, _, _, _, _, _, _, _ => none
        some ({ st with zf := zf' }, none)
      else none
    | none => none
  | .cmpAlImm8 imm =>
    let zf' := match (st.regs.get 0).byte 0 with
      | .lit b => some (b == UInt8.ofNat imm.toNat)
      | _ => none
    some ({ st with zf := zf' }, none)
  | .cmpR8Imm8Rex rex modrm imm =>
    let dst := (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)).toNat
    let zf' := match (st.regs.get dst).byte 0 with
      | .lit b => some (b == UInt8.ofNat imm.toNat)
      | _ => none
    some ({ st with zf := zf' }, none)
  | .cmpR64Imm8 rex modrm imm =>
    let dst := (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)).toNat
    let zf' := match st.regs.get dst with
      | .const64 v => some (v == imm.signExtend 64)
      | _ => none
    some ({ st with zf := zf' }, none)
  | .cmpRaxImm32 _ imm =>
    let zf' := match st.regs.get 0 with
      | .const64 v => some (v == imm.signExtend 64)
      | _ => none
    some ({ st with zf := zf' }, none)

/-! ### Soundness of `SymState.step` against `LoadOp.step` -/

private theorem zf_preserved {s u : KernelState} {cs : List Component} {zf : Option Bool}
    (hzf : zfHolds s zf) (ag : AgreesExcept cs s u) (hno : Component.flags ∉ cs) :
    zfHolds u zf := by
  intro b hb
  have hf : StatusFlags.ofRFLAGS u.RFLAGS = StatusFlags.ofRFLAGS s.RFLAGS := ag.agree .flags hno rfl
  rw [hf]; exact hzf b hb

private theorem zfHolds_some {s : KernelState} {b : Bool}
    (h : (StatusFlags.ofRFLAGS s.RFLAGS).ZF = b) : zfHolds s (some b) :=
  fun _ hb => by cases hb; exact h

private theorem zfHolds_none (s : KernelState) : zfHolds s none :=
  fun _ hb => by cases hb

private theorem bv64_add_ofNat (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem mem_store_step_sound {env : LoadEnv} {h : List Edge} {s u : KernelState} {st : SymState} {a : BitVec 64} {n : Nat} {val : BitVec n} {trackMem : Bool}
    (mc : Control.MachineControl h s) (active : Control.selected s)
    (ktab : KernelTables s u)
    (hst : st.Holds env s)
    (extEq : u.external = (applyWrites s [⟨(Operand.mem a : Operand n), val⟩]).external)
    (hmem : memLoad u.external a n = val)
    (ag : AgreesExcept [.mem a (n / 8), .rip] s u)
    (hbss : 0x408000 ≤ a.toNat ∧ a.toNat + n / 8 ≤ 0x554728)
    (bs : List SymByte) (hlen : bs.length = n / 8)
    (hbytes : ∀ (k : Nat) (hk : k < bs.length), (bs[k]'hk).ByteHolds env (storedByte val k)) :
    ({ st with mem := st.mem.putBytes a.toNat bs trackMem } : SymState).Holds env u ∧
    (∀ addr, addr < a.toNat ∨ a.toNat + n / 8 ≤ addr → Control.gateByte u addr = Control.gateByte s addr) := by
  have hout : ∀ addr, addr < a.toNat ∨ a.toNat + n / 8 ≤ addr → Control.gateByte u addr = Control.gateByte s addr :=
    fun addr out => gateByte_outside_single_mem mc active extEq (by omega) out
  refine ⟨⟨?_, ?_, ?_⟩, hout⟩
  · exact hst.1.pres_of_effect ag (fun j hmem' => by simp at hmem')
  · apply hst.2.1.putBytes (fun addr out => hout addr (hlen ▸ out))
    intro k hk
    have hk' : k < n / 8 := hlen ▸ hk
    have hgb := bss_word_byte_of_tables mc active ktab a val hmem k hk' (by omega) (by omega)
    exact SymByte.MemHolds.of_byte (hbytes k hk) hgb
  · exact zf_preserved hst.2.2 ag (by simp)

private theorem noMem_external_eq {s u : KernelState} {ws : List Write}
    (extEq : u.external = (applyWrites s ws).external)
    (hflat : ws.flatMap writeBytes = []) :
    ∀ a, Control.gateByte u a = Control.gateByte s a := by
  have h := gateByte_outside_noMem extEq hflat
  intro a; simp only [Control.gateByte, h]

private theorem loadOp_bytes_len_movM8Imm8 (am : AddrMode) (imm : BitVec 8) :
    (LoadOp.movM8Imm8 am imm).bytes.length = 3 + am.tail.length := by
  simp [LoadOp.bytes, immBytes]; omega
private theorem loadOp_bytes_len_movM16Imm16 (am : AddrMode) (imm : BitVec 16) :
    (LoadOp.movM16Imm16 am imm).bytes.length = 5 + am.tail.length := by
  simp [LoadOp.bytes, immBytes]; omega
private theorem loadOp_bytes_len_movM32Imm32 (am : AddrMode) (imm : BitVec 32) :
    (LoadOp.movM32Imm32 am imm).bytes.length = 6 + am.tail.length := by
  simp [LoadOp.bytes, immBytes]; omega
private theorem loadOp_bytes_len_movM64Imm32 (rex : UInt8) (am : AddrMode) (imm : BitVec 32) :
    (LoadOp.movM64Imm32 rex am imm).bytes.length = 7 + am.tail.length := by
  simp [LoadOp.bytes, immBytes]; omega
private theorem loadOp_bytes_len_movM8R8 (reg : BitVec 3) (am : AddrMode) :
    (LoadOp.movM8R8 reg am).bytes.length = 2 + am.tail.length := by
  simp [LoadOp.bytes]; omega
private theorem loadOp_bytes_len_movM8R8Rex (rex : UInt8) (reg : BitVec 3) (am : AddrMode) :
    (LoadOp.movM8R8Rex rex reg am).bytes.length = 3 + am.tail.length := by
  simp [LoadOp.bytes]; omega
private theorem loadOp_bytes_len_movM32R32 (reg : BitVec 3) (am : AddrMode) :
    (LoadOp.movM32R32 reg am).bytes.length = 2 + am.tail.length := by
  simp [LoadOp.bytes]; omega
private theorem loadOp_bytes_len_movM64R64 (rex : UInt8) (reg : BitVec 3) (am : AddrMode) :
    (LoadOp.movM64R64 rex reg am).bytes.length = 3 + am.tail.length := by
  simp [LoadOp.bytes]; omega
private theorem loadOp_bytes_len_movR64M64 (rex : UInt8) (reg : BitVec 3) (am : AddrMode) :
    (LoadOp.movR64M64 rex reg am).bytes.length = movLoadLen am := by
  simp [LoadOp.bytes, movLoadLen]; omega
private theorem loadOp_bytes_len_movR32M32 (reg : BitVec 3) (am : AddrMode) :
    (LoadOp.movR32M32 reg am).bytes.length = 2 + am.tail.length := by
  simp [LoadOp.bytes]; omega
private theorem loadOp_bytes_len_movzxR32M8 (reg : BitVec 3) (am : AddrMode) :
    (LoadOp.movzxR32M8 reg am).bytes.length = 3 + am.tail.length := by
  simp [LoadOp.bytes]; omega
private theorem loadOp_bytes_len_movzxR32M8Rex (rex : UInt8) (reg : BitVec 3) (am : AddrMode) :
    (LoadOp.movzxR32M8Rex rex reg am).bytes.length = 4 + am.tail.length := by
  simp [LoadOp.bytes]; omega
private theorem loadOp_bytes_len_leaR64 (rex : UInt8) (reg : BitVec 3) (am : AddrMode) :
    (LoadOp.leaR64 rex reg am).bytes.length = 3 + am.tail.length := by
  simp [LoadOp.bytes]; omega
private theorem loadOp_bytes_len_cmpM8Imm8 (am : AddrMode) (imm : UInt8) :
    (LoadOp.cmpM8Imm8 am imm).bytes.length = 3 + am.tail.length := by
  simp [LoadOp.bytes]; omega
private theorem loadOp_bytes_len_cmpM64Imm8 (rex : UInt8) (am : AddrMode) (imm : BitVec 8) :
    (LoadOp.cmpM64Imm8 rex am imm).bytes.length = 4 + am.tail.length := by
  simp [LoadOp.bytes, immBytes]; omega

private theorem read_mem_byte_holds {env : LoadEnv} {h : List Edge} {s : KernelState} {st : SymState}
    (m : Control.MachineControl h s) (active : Control.selected s) (hst : st.Holds env s)
    {a : BitVec 64} {n : Nat} (k : Nat) (hk : k < n / 8)
    (lo : 0x408000 ≤ a.toNat + k) (hi : a.toNat + k < 0x554728) :
    (st.mem.get (a.toNat + k)).ByteHolds env (storedByte (memLoad s.external a n) k) := by
  have hm := hst.2.1.get (a.toNat + k)
  cases hget : st.mem.get (a.toNat + k) with
  | unk => trivial
  | lit b =>
    rw [hget] at hm
    exact gateByte_read_eq_storedByte m active a k hk lo hi hm
  | buf id idx =>
    rw [hget] at hm
    obtain ⟨b, hidx, hgb⟩ := hm
    have heq := gateByte_read_eq_storedByte m active a k hk lo hi hgb
    rwa [heq]

private theorem selected_of_tables_sym {s u : KernelState} (active : Control.selected s) (ktab : KernelTables s u) :
    Control.selected u := by
  have hcur : u.external.current = s.external.current := ktab.project KernelData.current (fun _ _ => rfl)
  have htk : u.external.tasks = s.external.tasks := ktab.project KernelData.tasks (fun _ _ => rfl)
  exact ⟨hcur.trans active.1, by simpa only [KernelData.task?, htk] using active.2⟩

private theorem attempt_reg_eq (s : KernelState) (i : StepInputs) (r : BitVec 5) :
    (Operand.reg r : Operand 64).read (attemptState s i.bits) = (Operand.reg r : Operand 64).read s := rfl

private theorem attempt_reg32_eq (s : KernelState) (i : StepInputs) (r : BitVec 5) :
    (Operand.reg r : Operand 32).read (attemptState s i.bits) = ((Operand.reg r : Operand 64).read s).setWidth 32 := rfl

private theorem attempt_reg8_eq (s : KernelState) (i : StepInputs) (r : BitVec 5) :
    (Operand.reg r : Operand 8).read (attemptState s i.bits) = ((Operand.reg r : Operand 64).read s).setWidth 8 := rfl

set_option maxHeartbeats 3200000 in
/-- Master soundness theorem for one symbolic step over any checked `LoadOp`. -/
theorem SymState.step_sound {env : LoadEnv} {h : List Edge} {s : KernelState} {i : StepInputs} {u : KernelState} {es : List Event}
    (m : Control.MachineControl h s) (active : Control.selected s)
    {pc : Nat} {op : LoadOp} {trackMem : Bool} {st st' : SymState} {wr : Option (Nat × Nat)}
    (ok : checkLoadInsn pc op = true)
    (atPC : s.RIP = BitVec.ofNat 64 pc)
    (hst : st.Holds env s)
    (hstep : st.step pc op trackMem = some (st', wr))
    (run : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ Control.selected u ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
    u.RIP = BitVec.ofNat 64 (pc + op.bytes.length) ∧
    st'.Holds env u ∧
    (∀ addr, (match wr with | none => True | some (lo, w) => addr < lo ∨ lo + w ≤ addr) →
      Control.gateByte u addr = Control.gateByte s addr) := by
  have hpcLt : pc < 2 ^ 64 := by
    simp only [checkLoadInsn, Bool.and_eq_true, decide_eq_true_eq] at ok
    omega
  have hpcToNat : (BitVec.ofNat 64 pc).toNat = pc := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpcLt]
  have ok' : checkLoadInsn (BitVec.ofNat 64 pc).toNat op = true := by rwa [hpcToNat]
  have hnextPC : BitVec.ofNat 64 pc + BitVec.ofNat 64 op.bytes.length = BitVec.ofNat 64 (pc + op.bytes.length) := by
    apply BitVec.eq_of_toNat_eq; simp
  cases op with
  | movM8Imm8 am imm =>
    simp only [SymState.step] at hstep
    cases hev : evalAddrMode st.regs am (BitVec.ofNat 64 pc + BitVec.ofNat 64 (LoadOp.movM8Imm8 am imm).bytes.length) with
    | none => rw [hev] at hstep; cases hstep
    | some a =>
      rw [hev] at hstep; dsimp only at hstep
      cases hbssB : inBssB a 1 with
      | false => rw [hbssB] at hstep; cases hstep
      | true =>
        rw [hbssB] at hstep; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        simp only [inBssB, Bool.and_eq_true, decide_eq_true_eq] at hbssB
        have haddr : storeAddrAt (BitVec.ofNat 64 pc) am (3 + am.tail.length) s = a := by
          have := evalAddrMode_sound hst.1 hev
          rwa [loadOp_bytes_len_movM8Imm8] at this
        obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.movM8Imm8 am imm)
          ok' atPC (by change 0x408000 ≤ _ ∧ _ ≤ 0x554728; rw [haddr]; exact hbssB) run
        have haddrAtt : storeAddrAt (BitVec.ofNat 64 pc) am (3 + am.tail.length) (attemptState s i.bits) = a := haddr
        have hmemW : memLoad u.external a 8 = imm := by
          have w := holds.writes; simp only [LoadOp.effect, movM8Imm8Effect, storeEffect, haddrAtt] at w; exact w
        have hag : AgreesExcept [.mem a 1, .rip] s u := by
          have ag := holds.agrees
          simpa only [LoadOp.effect, movM8Imm8Effect, storeEffect, Effect.components, List.map, List.nil_append, List.cons_append,
            Write.component, Operand.component, haddrAtt] using ag
        have hext : u.external = (applyWrites s [⟨(Operand.mem a : Operand 8), imm⟩]).external := by
          simpa only [LoadOp.effect, movM8Imm8Effect, storeEffect, haddrAtt] using extEq
        obtain ⟨hst', hout⟩ := mem_store_step_sound (n := 8) m active ktab hst hext hmemW hag hbssB
          (litBytesOf imm 1) rfl (fun k hk => by
            have hk0 : k = 0 := by simp [litBytesOf] at hk; omega
            subst hk0; rfl)
        refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_, hst', hout⟩
        simpa [LoadOp.effect, movM8Imm8Effect, storeEffect, loadOp_bytes_len_movM8Imm8, ← bv64_add_ofNat] using holds.rip
  | movM16Imm16 am imm =>
    simp only [SymState.step] at hstep
    cases hev : evalAddrMode st.regs am (BitVec.ofNat 64 pc + BitVec.ofNat 64 (LoadOp.movM16Imm16 am imm).bytes.length) with
    | none => rw [hev] at hstep; cases hstep
    | some a =>
      rw [hev] at hstep; dsimp only at hstep
      cases hbssB : inBssB a 2 with
      | false => rw [hbssB] at hstep; cases hstep
      | true =>
        rw [hbssB] at hstep; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        simp only [inBssB, Bool.and_eq_true, decide_eq_true_eq] at hbssB
        have haddr : storeAddrAt (BitVec.ofNat 64 pc) am (5 + am.tail.length) s = a := by
          have := evalAddrMode_sound hst.1 hev; rwa [loadOp_bytes_len_movM16Imm16] at this
        obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.movM16Imm16 am imm)
          ok' atPC (by change 0x408000 ≤ _ ∧ _ ≤ 0x554728; rw [haddr]; exact hbssB) run
        have hmemW : memLoad u.external a 16 = imm := by
          have w := holds.writes; simp only [LoadOp.effect, movM16Imm16Effect, storeEffect] at w; exact haddr ▸ w
        have hag : AgreesExcept [.mem a 2, .rip] s u := by
          simpa only [LoadOp.effect, movM16Imm16Effect, storeEffect, Effect.components, List.map, List.nil_append, List.cons_append,
            Write.component, Operand.component, show storeAddrAt (BitVec.ofNat 64 pc) am (5 + am.tail.length) (attemptState s i.bits) = a from haddr] using holds.agrees
        have hext : u.external = (applyWrites s [⟨(Operand.mem a : Operand 16), imm⟩]).external := by
          simpa only [LoadOp.effect, movM16Imm16Effect, storeEffect, show storeAddrAt (BitVec.ofNat 64 pc) am (5 + am.tail.length) (attemptState s i.bits) = a from haddr] using extEq
        obtain ⟨hst', hout⟩ := mem_store_step_sound (n := 16) m active ktab hst hext hmemW hag hbssB
          (litBytesOf imm 2) rfl (fun k hk => by simp [litBytesOf, SymByte.ByteHolds])
        refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_, hst', hout⟩
        simpa [LoadOp.effect, movM16Imm16Effect, storeEffect, loadOp_bytes_len_movM16Imm16, ← bv64_add_ofNat] using holds.rip
  | movM32Imm32 am imm =>
    simp only [SymState.step] at hstep
    cases hev : evalAddrMode st.regs am (BitVec.ofNat 64 pc + BitVec.ofNat 64 (LoadOp.movM32Imm32 am imm).bytes.length) with
    | none => rw [hev] at hstep; cases hstep
    | some a =>
      rw [hev] at hstep; dsimp only at hstep
      cases hbssB : inBssB a 4 with
      | false => rw [hbssB] at hstep; cases hstep
      | true =>
        rw [hbssB] at hstep; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        simp only [inBssB, Bool.and_eq_true, decide_eq_true_eq] at hbssB
        have haddr : am.addr s (BitVec.ofNat 64 pc + BitVec.ofNat 64 (6 + am.tail.length)) = a := by
          have := evalAddrMode_sound hst.1 hev; rwa [loadOp_bytes_len_movM32Imm32] at this
        obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.movM32Imm32 am imm)
          ok' atPC (by change 0x408000 ≤ _ ∧ _ ≤ 0x554728; rw [haddr]; exact hbssB) run
        have haddrAtt : am.addr (attemptState s i.bits) (BitVec.ofNat 64 pc + BitVec.ofNat 64 (6 + am.tail.length)) = a := haddr
        have hmemW : memLoad u.external a 32 = imm := by
          have w := holds.writes; simp only [LoadOp.effect, movM32Imm32Effect, storeEffect, haddrAtt] at w; exact w
        have hag : AgreesExcept [.mem a 4, .rip] s u := by
          simpa only [LoadOp.effect, movM32Imm32Effect, storeEffect, Effect.components, List.map, List.nil_append, List.cons_append,
            Write.component, Operand.component, haddrAtt] using holds.agrees
        have hext : u.external = (applyWrites s [⟨(Operand.mem a : Operand 32), imm⟩]).external := by
          simpa only [LoadOp.effect, movM32Imm32Effect, storeEffect, haddrAtt] using extEq
        obtain ⟨hst', hout⟩ := mem_store_step_sound (n := 32) m active ktab hst hext hmemW hag hbssB
          (litBytesOf imm 4) rfl (fun k hk => by simp [litBytesOf, SymByte.ByteHolds])
        refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_, hst', hout⟩
        simpa [LoadOp.effect, movM32Imm32Effect, storeEffect, loadOp_bytes_len_movM32Imm32, ← bv64_add_ofNat] using holds.rip
  | movM64Imm32 rex am imm =>
    simp only [SymState.step] at hstep
    cases hev : evalAddrMode st.regs am (BitVec.ofNat 64 pc + BitVec.ofNat 64 (LoadOp.movM64Imm32 rex am imm).bytes.length) with
    | none => rw [hev] at hstep; cases hstep
    | some a =>
      rw [hev] at hstep; dsimp only at hstep
      cases hbssB : inBssB a 8 with
      | false => rw [hbssB] at hstep; cases hstep
      | true =>
        rw [hbssB] at hstep; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        simp only [inBssB, Bool.and_eq_true, decide_eq_true_eq] at hbssB
        have haddr : storeAddrAt (BitVec.ofNat 64 pc) am (7 + am.tail.length) s = a := by
          have := evalAddrMode_sound hst.1 hev; rwa [loadOp_bytes_len_movM64Imm32] at this
        obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.movM64Imm32 rex am imm)
          ok' atPC (by change 0x408000 ≤ _ ∧ _ ≤ 0x554728; rw [haddr]; exact hbssB) run
        have haddrAtt : storeAddrAt (BitVec.ofNat 64 pc) am (7 + am.tail.length) (attemptState s i.bits) = a := haddr
        have hmemW : memLoad u.external a 64 = imm.signExtend 64 := by
          have w := holds.writes; simp only [LoadOp.effect, movM64Imm32Effect, storeEffect, haddrAtt] at w; exact w
        have hag : AgreesExcept [.mem a 8, .rip] s u := by
          simpa only [LoadOp.effect, movM64Imm32Effect, storeEffect, Effect.components, List.map, List.nil_append, List.cons_append,
            Write.component, Operand.component, haddrAtt] using holds.agrees
        have hext : u.external = (applyWrites s [⟨(Operand.mem a : Operand 64), imm.signExtend 64⟩]).external := by
          simpa only [LoadOp.effect, movM64Imm32Effect, storeEffect, haddrAtt] using extEq
        obtain ⟨hst', hout⟩ := mem_store_step_sound (n := 64) m active ktab hst hext hmemW hag hbssB
          (litBytesOf (imm.signExtend 64) 8) rfl (fun k hk => by simp [litBytesOf, SymByte.ByteHolds])
        refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_, hst', hout⟩
        simpa [LoadOp.effect, movM64Imm32Effect, storeEffect, loadOp_bytes_len_movM64Imm32, ← bv64_add_ofNat] using holds.rip
  | movM8R8 reg am =>
    simp only [SymState.step] at hstep
    cases hev : evalAddrMode st.regs am (BitVec.ofNat 64 pc + BitVec.ofNat 64 (LoadOp.movM8R8 reg am).bytes.length) with
    | none => rw [hev] at hstep; cases hstep
    | some a =>
      rw [hev] at hstep; dsimp only at hstep
      cases hbssB : inBssB a 1 with
      | false => rw [hbssB] at hstep; cases hstep
      | true =>
        rw [hbssB] at hstep; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        simp only [inBssB, Bool.and_eq_true, decide_eq_true_eq] at hbssB
        have haddr : am.addr s (BitVec.ofNat 64 pc + BitVec.ofNat 64 (2 + am.tail.length)) = a := by
          have := evalAddrMode_sound hst.1 hev; rwa [loadOp_bytes_len_movM8R8] at this
        obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.movM8R8 reg am)
          ok' atPC (by change 0x408000 ≤ _ ∧ _ ≤ 0x554728; rw [haddr]; exact hbssB) run
        have haddrAtt : am.addr (attemptState s i.bits) (BitVec.ofNat 64 pc + BitVec.ofNat 64 (2 + am.tail.length)) = a := haddr
        let src := gprNumber 0 0 reg
        have hsrcLt : src.toNat < 16 := gprNumber_lt16 0 reg
        have hmemW : memLoad u.external a 8 = ((Operand.reg src : Operand 64).read s).setWidth 8 := by
          have w := holds.writes; simp only [LoadOp.effect, movM8R8Effect, storeEffect, haddrAtt] at w; exact w
        have hag : AgreesExcept [.mem a 1, .rip] s u := by
          simpa only [LoadOp.effect, movM8R8Effect, storeEffect, Effect.components, List.map, List.nil_append, List.cons_append,
            Write.component, Operand.component, haddrAtt] using holds.agrees
        have hext : u.external = (applyWrites s [⟨(Operand.mem a : Operand 8), ((Operand.reg src : Operand 64).read s).setWidth 8⟩]).external := by
          simpa only [LoadOp.effect, movM8R8Effect, storeEffect, haddrAtt, attempt_reg8_eq] using extEq
        obtain ⟨hst', hout⟩ := mem_store_step_sound (n := 8) m active ktab hst hext hmemW hag hbssB
          [(st.regs.get src.toNat).byte 0] rfl (fun k hk => by
            have hk0 : k = 0 := by simp at hk; omega
            subst hk0
            simp only [List.getElem_cons_zero, storedByte_setWidth8_of_64, gpr_val_eq_fin s src hsrcLt]
            exact (hst.1 ⟨src.toNat, hsrcLt⟩).byte 0 (by decide))
        refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_, hst', hout⟩
        simpa [LoadOp.effect, movM8R8Effect, storeEffect, loadOp_bytes_len_movM8R8, ← bv64_add_ofNat] using holds.rip
  | movM8R8Rex rex reg am =>
    simp only [SymState.step] at hstep
    cases hev : evalAddrMode st.regs am (BitVec.ofNat 64 pc + BitVec.ofNat 64 (LoadOp.movM8R8Rex rex reg am).bytes.length) with
    | none => rw [hev] at hstep; cases hstep
    | some a =>
      rw [hev] at hstep; dsimp only at hstep
      cases hbssB : inBssB a 1 with
      | false => rw [hbssB] at hstep; cases hstep
      | true =>
        rw [hbssB] at hstep; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        simp only [inBssB, Bool.and_eq_true, decide_eq_true_eq] at hbssB
        have haddr : am.addr s (BitVec.ofNat 64 pc + BitVec.ofNat 64 (3 + am.tail.length)) = a := by
          have := evalAddrMode_sound hst.1 hev; rwa [loadOp_bytes_len_movM8R8Rex] at this
        obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.movM8R8Rex rex reg am)
          ok' atPC (by change 0x408000 ≤ _ ∧ _ ≤ 0x554728; rw [haddr]; exact hbssB) run
        have haddrAtt : am.addr (attemptState s i.bits) (BitVec.ofNat 64 pc + BitVec.ofNat 64 (3 + am.tail.length)) = a := haddr
        let src := gprNumber 0 (rexR rex.toBitVec) reg
        have hsrcLt : src.toNat < 16 := gprNumber_lt16 _ reg
        have hmemW : memLoad u.external a 8 = ((Operand.reg src : Operand 64).read s).setWidth 8 := by
          have w := holds.writes; simp only [LoadOp.effect, movM8R8Effect, storeEffect, haddrAtt] at w; exact w
        have hag : AgreesExcept [.mem a 1, .rip] s u := by
          simpa only [LoadOp.effect, movM8R8Effect, storeEffect, Effect.components, List.map, List.nil_append, List.cons_append,
            Write.component, Operand.component, haddrAtt] using holds.agrees
        have hext : u.external = (applyWrites s [⟨(Operand.mem a : Operand 8), ((Operand.reg src : Operand 64).read s).setWidth 8⟩]).external := by
          simpa only [LoadOp.effect, movM8R8Effect, storeEffect, haddrAtt, attempt_reg8_eq] using extEq
        obtain ⟨hst', hout⟩ := mem_store_step_sound (n := 8) m active ktab hst hext hmemW hag hbssB
          [(st.regs.get src.toNat).byte 0] rfl (fun k hk => by
            have hk0 : k = 0 := by simp at hk; omega
            subst hk0
            simp only [List.getElem_cons_zero, storedByte_setWidth8_of_64, gpr_val_eq_fin s src hsrcLt]
            exact (hst.1 ⟨src.toNat, hsrcLt⟩).byte 0 (by decide))
        refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_, hst', hout⟩
        simpa [LoadOp.effect, movM8R8Effect, storeEffect, loadOp_bytes_len_movM8R8Rex, ← bv64_add_ofNat] using holds.rip
  | movM32R32 reg am =>
    simp only [SymState.step] at hstep
    cases hev : evalAddrMode st.regs am (BitVec.ofNat 64 pc + BitVec.ofNat 64 (LoadOp.movM32R32 reg am).bytes.length) with
    | none => rw [hev] at hstep; cases hstep
    | some a =>
      rw [hev] at hstep; dsimp only at hstep
      cases hbssB : inBssB a 4 with
      | false => rw [hbssB] at hstep; cases hstep
      | true =>
        rw [hbssB] at hstep; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        simp only [inBssB, Bool.and_eq_true, decide_eq_true_eq] at hbssB
        have haddr : am.addr s (BitVec.ofNat 64 pc + BitVec.ofNat 64 (2 + am.tail.length)) = a := by
          have := evalAddrMode_sound hst.1 hev; rwa [loadOp_bytes_len_movM32R32] at this
        obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.movM32R32 reg am)
          ok' atPC (by change 0x408000 ≤ _ ∧ _ ≤ 0x554728; rw [haddr]; exact hbssB) run
        have haddrAtt : am.addr (attemptState s i.bits) (BitVec.ofNat 64 pc + BitVec.ofNat 64 (2 + am.tail.length)) = a := haddr
        let src := gprNumber 0 0 reg
        have hsrcLt : src.toNat < 16 := gprNumber_lt16 0 reg
        have hmemW : memLoad u.external a 32 = ((Operand.reg src : Operand 64).read s).setWidth 32 := by
          have w := holds.writes; simp only [LoadOp.effect, movM32R32LowEffect, storeEffect, haddrAtt] at w; exact w
        have hag : AgreesExcept [.mem a 4, .rip] s u := by
          simpa only [LoadOp.effect, movM32R32LowEffect, storeEffect, Effect.components, List.map, List.nil_append, List.cons_append,
            Write.component, Operand.component, haddrAtt] using holds.agrees
        have hext : u.external = (applyWrites s [⟨(Operand.mem a : Operand 32), ((Operand.reg src : Operand 64).read s).setWidth 32⟩]).external := by
          simpa only [LoadOp.effect, movM32R32LowEffect, storeEffect, haddrAtt, attempt_reg32_eq] using extEq
        obtain ⟨hst', hout⟩ := mem_store_step_sound (n := 32) m active ktab hst hext hmemW hag hbssB
          (regBytes (st.regs.get src.toNat) 4) (by simp [regBytes]) (fun k hk => by
            have hk4 : k < 4 := by simpa [regBytes] using hk
            simp only [regBytes, List.getElem_map, List.getElem_range, storedByte_setWidth32_of_64 _ k hk4,
              gpr_val_eq_fin s src hsrcLt]
            exact (hst.1 ⟨src.toNat, hsrcLt⟩).byte k (by omega))
        refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_, hst', hout⟩
        simpa [LoadOp.effect, movM32R32LowEffect, storeEffect, loadOp_bytes_len_movM32R32, ← bv64_add_ofNat] using holds.rip
  | movM64R64 rex reg am =>
    simp only [SymState.step] at hstep
    cases hev : evalAddrMode st.regs am (BitVec.ofNat 64 pc + BitVec.ofNat 64 (LoadOp.movM64R64 rex reg am).bytes.length) with
    | none => rw [hev] at hstep; cases hstep
    | some a =>
      rw [hev] at hstep; dsimp only at hstep
      cases hbssB : inBssB a 8 with
      | false => rw [hbssB] at hstep; cases hstep
      | true =>
        rw [hbssB] at hstep; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        simp only [inBssB, Bool.and_eq_true, decide_eq_true_eq] at hbssB
        have haddr : storeAddrAt (BitVec.ofNat 64 pc) am (3 + am.tail.length) s = a := by
          have := evalAddrMode_sound hst.1 hev; rwa [loadOp_bytes_len_movM64R64] at this
        obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.movM64R64 rex reg am)
          ok' atPC (by change 0x408000 ≤ _ ∧ _ ≤ 0x554728; rw [haddr]; exact hbssB) run
        have haddrAtt : storeAddrAt (BitVec.ofNat 64 pc) am (3 + am.tail.length) (attemptState s i.bits) = a := haddr
        let src := gprNumber 0 (rexR rex.toBitVec) reg
        have hsrcLt : src.toNat < 16 := gprNumber_lt16 _ reg
        have hmemW : memLoad u.external a 64 = (Operand.reg src : Operand 64).read s := by
          have w := holds.writes; simp only [LoadOp.effect, movM64R64Effect, storeEffect, haddrAtt] at w; exact w
        have hag : AgreesExcept [.mem a 8, .rip] s u := by
          simpa only [LoadOp.effect, movM64R64Effect, storeEffect, Effect.components, List.map, List.nil_append, List.cons_append,
            Write.component, Operand.component, haddrAtt] using holds.agrees
        have hext : u.external = (applyWrites s [⟨(Operand.mem a : Operand 64), (Operand.reg src : Operand 64).read s⟩]).external := by
          simpa only [LoadOp.effect, movM64R64Effect, storeEffect, haddrAtt, attempt_reg_eq] using extEq
        obtain ⟨hst', hout⟩ := mem_store_step_sound (n := 64) m active ktab hst hext hmemW hag hbssB
          (regBytes (st.regs.get src.toNat) 8) (by simp [regBytes]) (fun k hk => by
            have hk8 : k < 8 := by simpa [regBytes] using hk
            simp only [regBytes, List.getElem_map, List.getElem_range, gpr_val_eq_fin s src hsrcLt]
            exact (hst.1 ⟨src.toNat, hsrcLt⟩).byte k hk8)
        refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_, hst', hout⟩
        simpa [LoadOp.effect, movM64R64Effect, storeEffect, loadOp_bytes_len_movM64R64, ← bv64_add_ofNat] using holds.rip
  | movR64M64 rex reg am =>
    simp only [SymState.step] at hstep
    cases hev : evalAddrMode st.regs am (BitVec.ofNat 64 pc + BitVec.ofNat 64 (LoadOp.movR64M64 rex reg am).bytes.length) with
    | none => rw [hev] at hstep; cases hstep
    | some a =>
      rw [hev] at hstep; dsimp only at hstep
      cases hbssB : inBssB a 8 with
      | false => rw [hbssB] at hstep; cases hstep
      | true =>
        rw [hbssB] at hstep; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        simp only [inBssB, Bool.and_eq_true, decide_eq_true_eq] at hbssB
        have haddr : am.addr s (BitVec.ofNat 64 pc + BitVec.ofNat 64 (movLoadLen am)) = a := by
          have := evalAddrMode_sound hst.1 hev; rwa [loadOp_bytes_len_movR64M64] at this
        obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.movR64M64 rex reg am)
          ok' atPC (by change 0x408000 ≤ _ ∧ _ ≤ 0x554728; rw [haddr]; exact hbssB) run
        have hgbEq : ∀ addr, Control.gateByte u addr = Control.gateByte s addr :=
          noMem_external_eq extEq (by simp [LoadOp.effect, movR64M64Effect, writeBytes])
        let dst := gprNumber 0 (rexR rex.toBitVec) reg
        have hdstLt : dst.toNat < 16 := gprNumber_lt16 _ reg
        have hwrite : (Operand.reg dst : Operand 64).read u = memLoad s.external a 64 := by
          have w := holds.writes; simp only [LoadOp.effect, movR64M64Effect] at w
          have haddrAtt : am.addr (attemptState s i.bits) (BitVec.ofNat 64 pc + BitVec.ofNat 64 (movLoadLen am)) = a := haddr
          rw [haddrAtt] at w; exact w
        have hsym : (SymReg.ofBytes (st.mem.get a.toNat) (st.mem.get (a.toNat + 1))
            (st.mem.get (a.toNat + 2)) (st.mem.get (a.toNat + 3))
            (st.mem.get (a.toNat + 4)) (st.mem.get (a.toNat + 5))
            (st.mem.get (a.toNat + 6)) (st.mem.get (a.toNat + 7))).Holds env (memLoad s.external a 64) :=
          SymReg.Holds.of_bytes
            (by simpa using read_mem_byte_holds m active hst (a := a) (n := 64) 0 (by decide) (by omega) (by omega))
            (read_mem_byte_holds m active hst (a := a) (n := 64) 1 (by decide) (by omega) (by omega))
            (read_mem_byte_holds m active hst (a := a) (n := 64) 2 (by decide) (by omega) (by omega))
            (read_mem_byte_holds m active hst (a := a) (n := 64) 3 (by decide) (by omega) (by omega))
            (read_mem_byte_holds m active hst (a := a) (n := 64) 4 (by decide) (by omega) (by omega))
            (read_mem_byte_holds m active hst (a := a) (n := 64) 5 (by decide) (by omega) (by omega))
            (read_mem_byte_holds m active hst (a := a) (n := 64) 6 (by decide) (by omega) (by omega))
            (read_mem_byte_holds m active hst (a := a) (n := 64) 7 (by decide) (by omega) (by omega))
        have hag := holds.agrees
        simp only [LoadOp.effect, movR64M64Effect, Effect.components, List.map, Write.component, Operand.component, List.nil_append, List.cons_append] at hag
        refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_,
          ⟨hst.1.set_of_effect hdstLt hwrite hsym hag (fun j hj hm => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with hm | hm
              · exact gprNumber_eq_reg dst hdstLt j hj (Component.reg.inj hm)
              · cases hm),
           fun p hp => (hst.2.1 p hp).of_gateByte_eq (hgbEq p.1),
           zf_preserved hst.2.2 hag (by simp)⟩,
          fun addr _ => hgbEq addr⟩
        simpa [LoadOp.effect, movR64M64Effect, loadOp_bytes_len_movR64M64, ← bv64_add_ofNat] using holds.rip
  | movR32M32 reg am =>
    simp only [SymState.step] at hstep
    cases hev : evalAddrMode st.regs am (BitVec.ofNat 64 pc + BitVec.ofNat 64 (LoadOp.movR32M32 reg am).bytes.length) with
    | none => rw [hev] at hstep; cases hstep
    | some a =>
      rw [hev] at hstep; dsimp only at hstep
      cases hbssB : inBssB a 4 with
      | false => rw [hbssB] at hstep; cases hstep
      | true =>
        rw [hbssB] at hstep; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        simp only [inBssB, Bool.and_eq_true, decide_eq_true_eq] at hbssB
        have haddr : am.addr s (BitVec.ofNat 64 pc + BitVec.ofNat 64 (2 + am.tail.length)) = a := by
          have := evalAddrMode_sound hst.1 hev; rwa [loadOp_bytes_len_movR32M32] at this
        obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.movR32M32 reg am)
          ok' atPC (by change 0x408000 ≤ _ ∧ _ ≤ 0x554728; rw [haddr]; exact hbssB) run
        have hgbEq : ∀ addr, Control.gateByte u addr = Control.gateByte s addr :=
          noMem_external_eq extEq (by simp [LoadOp.effect, movR32M32LowEffect, writeBytes])
        let dst := gprNumber 0 0 reg
        have hdstLt : dst.toNat < 16 := gprNumber_lt16 0 reg
        have hwrite : (Operand.reg dst : Operand 64).read u = (memLoad s.external a 32).setWidth 64 := by
          have w := holds.writes; simp only [LoadOp.effect, movR32M32LowEffect] at w
          have haddrAtt : am.addr (attemptState s i.bits) (BitVec.ofNat 64 pc + BitVec.ofNat 64 (2 + am.tail.length)) = a := haddr
          rw [haddrAtt] at w; exact w
        have hsym : (SymReg.ofBytes (st.mem.get a.toNat) (st.mem.get (a.toNat + 1))
            (st.mem.get (a.toNat + 2)) (st.mem.get (a.toNat + 3))
            (.lit 0) (.lit 0) (.lit 0) (.lit 0)).Holds env ((memLoad s.external a 32).setWidth 64) :=
          SymReg.Holds.of_bytes
            (by rw [storedByte_setWidth64_of_32]; simpa using read_mem_byte_holds m active hst (a := a) (n := 32) 0 (by decide) (by omega) (by omega))
            (by rw [storedByte_setWidth64_of_32]; exact read_mem_byte_holds m active hst (a := a) (n := 32) 1 (by decide) (by omega) (by omega))
            (by rw [storedByte_setWidth64_of_32]; exact read_mem_byte_holds m active hst (a := a) (n := 32) 2 (by decide) (by omega) (by omega))
            (by rw [storedByte_setWidth64_of_32]; exact read_mem_byte_holds m active hst (a := a) (n := 32) 3 (by decide) (by omega) (by omega))
            (by rw [storedByte_setWidth64_of_32]; rfl) (by rw [storedByte_setWidth64_of_32]; rfl)
            (by rw [storedByte_setWidth64_of_32]; rfl) (by rw [storedByte_setWidth64_of_32]; rfl)
        have hag := holds.agrees
        simp only [LoadOp.effect, movR32M32LowEffect, Effect.components, List.map, Write.component, Operand.component, List.nil_append, List.cons_append] at hag
        refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_,
          ⟨hst.1.set_of_effect hdstLt hwrite hsym hag (fun j hj hm => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with hm | hm
              · exact gprNumber_eq_reg dst hdstLt j hj (Component.reg.inj hm)
              · cases hm),
           fun p hp => (hst.2.1 p hp).of_gateByte_eq (hgbEq p.1),
           zf_preserved hst.2.2 hag (by simp)⟩,
          fun addr _ => hgbEq addr⟩
        simpa [LoadOp.effect, movR32M32LowEffect, loadOp_bytes_len_movR32M32, ← bv64_add_ofNat] using holds.rip
  | movzxR32M8 reg am =>
    simp only [SymState.step] at hstep
    cases hev : evalAddrMode st.regs am (BitVec.ofNat 64 pc + BitVec.ofNat 64 (LoadOp.movzxR32M8 reg am).bytes.length) with
    | none => rw [hev] at hstep; cases hstep
    | some a =>
      rw [hev] at hstep; dsimp only at hstep
      cases hbssB : inBssB a 1 with
      | false => rw [hbssB] at hstep; cases hstep
      | true =>
        rw [hbssB] at hstep; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        simp only [inBssB, Bool.and_eq_true, decide_eq_true_eq] at hbssB
        have haddr : am.addr s (BitVec.ofNat 64 pc + BitVec.ofNat 64 (3 + am.tail.length)) = a := by
          have := evalAddrMode_sound hst.1 hev; rwa [loadOp_bytes_len_movzxR32M8] at this
        obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.movzxR32M8 reg am)
          ok' atPC (by change 0x408000 ≤ _ ∧ _ ≤ 0x554728; rw [haddr]; exact hbssB) run
        have hgbEq : ∀ addr, Control.gateByte u addr = Control.gateByte s addr :=
          noMem_external_eq extEq (by simp [LoadOp.effect, movzxR32M8Effect, writeBytes])
        let dst := gprNumber 0 0 reg
        have hdstLt : dst.toNat < 16 := gprNumber_lt16 0 reg
        have hwrite : (Operand.reg dst : Operand 64).read u = (memLoad s.external a 8).setWidth 64 := by
          have w := holds.writes; simp only [LoadOp.effect, movzxR32M8Effect] at w
          have haddrAtt : am.addr (attemptState s i.bits) (BitVec.ofNat 64 pc + BitVec.ofNat 64 (3 + am.tail.length)) = a := haddr
          rw [haddrAtt] at w; exact w
        have hsym : (SymReg.ofBytes (st.mem.get a.toNat) (.lit 0) (.lit 0) (.lit 0)
            (.lit 0) (.lit 0) (.lit 0) (.lit 0)).Holds env ((memLoad s.external a 8).setWidth 64) :=
          SymReg.Holds.of_bytes
            (by rw [storedByte_setWidth64_of_8]; simpa [storedByte] using read_mem_byte_holds m active hst (a := a) (n := 8) 0 (by decide) (by omega) (by omega))
            (by rw [storedByte_setWidth64_of_8]; rfl) (by rw [storedByte_setWidth64_of_8]; rfl)
            (by rw [storedByte_setWidth64_of_8]; rfl) (by rw [storedByte_setWidth64_of_8]; rfl)
            (by rw [storedByte_setWidth64_of_8]; rfl) (by rw [storedByte_setWidth64_of_8]; rfl)
            (by rw [storedByte_setWidth64_of_8]; rfl)
        have hag := holds.agrees
        simp only [LoadOp.effect, movzxR32M8Effect, Effect.components, List.map, Write.component, Operand.component, List.nil_append, List.cons_append] at hag
        refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_,
          ⟨hst.1.set_of_effect hdstLt hwrite hsym hag (fun j hj hm => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with hm | hm
              · exact gprNumber_eq_reg dst hdstLt j hj (Component.reg.inj hm)
              · cases hm),
           fun p hp => (hst.2.1 p hp).of_gateByte_eq (hgbEq p.1),
           zf_preserved hst.2.2 hag (by simp)⟩,
          fun addr _ => hgbEq addr⟩
        simpa [LoadOp.effect, movzxR32M8Effect, loadOp_bytes_len_movzxR32M8, ← bv64_add_ofNat] using holds.rip
  | movzxR32M8Rex rex reg am =>
    simp only [SymState.step] at hstep
    cases hev : evalAddrMode st.regs am (BitVec.ofNat 64 pc + BitVec.ofNat 64 (LoadOp.movzxR32M8Rex rex reg am).bytes.length) with
    | none => rw [hev] at hstep; cases hstep
    | some a =>
      rw [hev] at hstep; dsimp only at hstep
      cases hbssB : inBssB a 1 with
      | false => rw [hbssB] at hstep; cases hstep
      | true =>
        rw [hbssB] at hstep; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        simp only [inBssB, Bool.and_eq_true, decide_eq_true_eq] at hbssB
        have haddr : am.addr s (BitVec.ofNat 64 pc + BitVec.ofNat 64 (4 + am.tail.length)) = a := by
          have := evalAddrMode_sound hst.1 hev; rwa [loadOp_bytes_len_movzxR32M8Rex] at this
        obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.movzxR32M8Rex rex reg am)
          ok' atPC (by change 0x408000 ≤ _ ∧ _ ≤ 0x554728; rw [haddr]; exact hbssB) run
        have hgbEq : ∀ addr, Control.gateByte u addr = Control.gateByte s addr :=
          noMem_external_eq extEq (by simp [LoadOp.effect, movzxR32M8Effect, writeBytes])
        let dst := gprNumber 0 (rexR rex.toBitVec) reg
        have hdstLt : dst.toNat < 16 := gprNumber_lt16 _ reg
        have hwrite : (Operand.reg dst : Operand 64).read u = (memLoad s.external a 8).setWidth 64 := by
          have w := holds.writes; simp only [LoadOp.effect, movzxR32M8Effect] at w
          have haddrAtt : am.addr (attemptState s i.bits) (BitVec.ofNat 64 pc + BitVec.ofNat 64 (4 + am.tail.length)) = a := haddr
          rw [haddrAtt] at w; exact w
        have hsym : (SymReg.ofBytes (st.mem.get a.toNat) (.lit 0) (.lit 0) (.lit 0)
            (.lit 0) (.lit 0) (.lit 0) (.lit 0)).Holds env ((memLoad s.external a 8).setWidth 64) :=
          SymReg.Holds.of_bytes
            (by rw [storedByte_setWidth64_of_8]; simpa [storedByte] using read_mem_byte_holds m active hst (a := a) (n := 8) 0 (by decide) (by omega) (by omega))
            (by rw [storedByte_setWidth64_of_8]; rfl) (by rw [storedByte_setWidth64_of_8]; rfl)
            (by rw [storedByte_setWidth64_of_8]; rfl) (by rw [storedByte_setWidth64_of_8]; rfl)
            (by rw [storedByte_setWidth64_of_8]; rfl) (by rw [storedByte_setWidth64_of_8]; rfl)
            (by rw [storedByte_setWidth64_of_8]; rfl)
        have hag := holds.agrees
        simp only [LoadOp.effect, movzxR32M8Effect, Effect.components, List.map, Write.component, Operand.component, List.nil_append, List.cons_append] at hag
        refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_,
          ⟨hst.1.set_of_effect hdstLt hwrite hsym hag (fun j hj hm => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with hm | hm
              · exact gprNumber_eq_reg dst hdstLt j hj (Component.reg.inj hm)
              · cases hm),
           fun p hp => (hst.2.1 p hp).of_gateByte_eq (hgbEq p.1),
           zf_preserved hst.2.2 hag (by simp)⟩,
          fun addr _ => hgbEq addr⟩
        simpa [LoadOp.effect, movzxR32M8Effect, loadOp_bytes_len_movzxR32M8Rex, ← bv64_add_ofNat] using holds.rip
  | leaR64 rex reg am =>
    simp only [SymState.step] at hstep
    cases hev : evalAddrMode st.regs am (BitVec.ofNat 64 pc + BitVec.ofNat 64 (LoadOp.leaR64 rex reg am).bytes.length) with
    | none => rw [hev] at hstep; cases hstep
    | some a =>
      rw [hev] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl⟩ := hstep
      have haddr : am.addr s (BitVec.ofNat 64 pc + BitVec.ofNat 64 (3 + am.tail.length)) = a := by
        have := evalAddrMode_sound hst.1 hev; rwa [loadOp_bytes_len_leaR64] at this
      obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.leaR64 rex reg am)
        ok' atPC trivial run
      have hgbEq : ∀ addr, Control.gateByte u addr = Control.gateByte s addr :=
        noMem_external_eq extEq (by simp [LoadOp.effect, leaR64Effect, writeBytes])
      let dst := gprNumber 0 (rexR rex.toBitVec) reg
      have hdstLt : dst.toNat < 16 := gprNumber_lt16 _ reg
      have hwrite : (Operand.reg dst : Operand 64).read u = a := by
        have w := holds.writes; have haddrAtt : am.addr (attemptState s i.bits) (BitVec.ofNat 64 pc + BitVec.ofNat 64 (3 + am.tail.length)) = a := haddr
        simp only [LoadOp.effect, leaR64Effect, Write.AllHold, leaLen, haddrAtt] at w; exact w
      have hag := holds.agrees
      simp only [LoadOp.effect, leaR64Effect, Effect.components, List.map, Write.component, Operand.component, List.nil_append, List.cons_append] at hag
      refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_,
        ⟨hst.1.set_of_effect hdstLt hwrite rfl hag (fun j hj hm => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with hm | hm
            · exact gprNumber_eq_reg dst hdstLt j hj (Component.reg.inj hm)
            · cases hm),
         fun p hp => (hst.2.1 p hp).of_gateByte_eq (hgbEq p.1),
         zf_preserved hst.2.2 hag (by simp)⟩,
        fun addr _ => hgbEq addr⟩
      simpa [LoadOp.effect, leaR64Effect, leaLen, loadOp_bytes_len_leaR64, ← bv64_add_ofNat] using holds.rip
  | movR64Imm32 rex modrm imm =>
    simp only [SymState.step, Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.movR64Imm32 rex modrm imm) ok' atPC trivial run
    have hgbEq := noMem_external_eq extEq (by simp [LoadOp.effect, movR64Imm32Effect, writeBytes])
    let dst := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
    have hdstLt : dst.toNat < 16 := gprNumber_lt16 _ _
    have hag := holds.agrees
    simp only [LoadOp.effect, movR64Imm32Effect, Effect.components, List.map, Write.component, Operand.component, List.nil_append, List.cons_append] at hag
    refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_,
      ⟨hst.1.set_of_effect hdstLt holds.writes rfl hag (fun j hj hm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with hm | hm
          · exact gprNumber_eq_reg dst hdstLt j hj (Component.reg.inj hm)
          · cases hm),
       fun p hp => (hst.2.1 p hp).of_gateByte_eq (hgbEq p.1),
       zf_preserved hst.2.2 hag (by simp)⟩,
      fun addr _ => hgbEq addr⟩
    simpa [LoadOp.effect, movR64Imm32Effect, LoadOp.bytes, immBytes, ← bv64_add_ofNat] using holds.rip
  | movR32Imm32 op imm =>
    simp only [SymState.step, Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.movR32Imm32 op imm) ok' atPC trivial run
    have hgbEq := noMem_external_eq extEq (by simp [LoadOp.effect, movR32Imm32Effect, writeBytes])
    let dst := gprNumber 0 0 (opcodeReg op)
    have hdstLt : dst.toNat < 16 := gprNumber_lt16 _ _
    have hag := holds.agrees
    simp only [LoadOp.effect, movR32Imm32Effect, Effect.components, List.map, Write.component, Operand.component, List.nil_append, List.cons_append] at hag
    refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_,
      ⟨hst.1.set_of_effect hdstLt holds.writes rfl hag (fun j hj hm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with hm | hm
          · exact gprNumber_eq_reg dst hdstLt j hj (Component.reg.inj hm)
          · cases hm),
       fun p hp => (hst.2.1 p hp).of_gateByte_eq (hgbEq p.1),
       zf_preserved hst.2.2 hag (by simp)⟩,
      fun addr _ => hgbEq addr⟩
    simpa [LoadOp.effect, movR32Imm32Effect, LoadOp.bytes, immBytes, ← bv64_add_ofNat] using holds.rip
  | movR32Imm32Rex rex op imm =>
    simp only [SymState.step, Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.movR32Imm32Rex rex op imm) ok' atPC trivial run
    have hgbEq := noMem_external_eq extEq (by simp [LoadOp.effect, movR32Imm32Effect, writeBytes])
    let dst := gprNumber 0 (rexB rex.toBitVec) (opcodeReg op)
    have hdstLt : dst.toNat < 16 := gprNumber_lt16 _ _
    have hag := holds.agrees
    simp only [LoadOp.effect, movR32Imm32Effect, Effect.components, List.map, Write.component, Operand.component, List.nil_append, List.cons_append] at hag
    refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_,
      ⟨hst.1.set_of_effect hdstLt holds.writes rfl hag (fun j hj hm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with hm | hm
          · exact gprNumber_eq_reg dst hdstLt j hj (Component.reg.inj hm)
          · cases hm),
       fun p hp => (hst.2.1 p hp).of_gateByte_eq (hgbEq p.1),
       zf_preserved hst.2.2 hag (by simp)⟩,
      fun addr _ => hgbEq addr⟩
    simpa [LoadOp.effect, movR32Imm32Effect, LoadOp.bytes, immBytes, ← bv64_add_ofNat] using holds.rip
  | movR8Imm8 op imm =>
    simp only [SymState.step, Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.movR8Imm8 op imm) ok' atPC trivial run
    have hgbEq := noMem_external_eq extEq (by simp [LoadOp.effect, movR8Imm8Effect, writeBytes])
    let dst := gprNumber 0 0 (opcodeReg op)
    have hdstLt : dst.toNat < 16 := gprNumber_lt16 _ _
    have hag := holds.agrees
    simp only [LoadOp.effect, movR8Imm8Effect, Effect.components, List.map, Write.component, Operand.component, List.nil_append, List.cons_append] at hag
    have hwrite : (Operand.reg dst : Operand 64).read u = mergeGPR 8 imm (s.GPR[dst.toNat]'(by omega)) := by
      have w := holds.writes; simp only [LoadOp.effect, movR8Imm8Effect, attempt_reg_eq, gpr_val_eq_fin s dst hdstLt] at w; exact w
    refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_,
      ⟨hst.1.set_of_effect hdstLt hwrite ((hst.1 ⟨dst.toNat, hdstLt⟩).setLow8 rfl) hag (fun j hj hm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with hm | hm
          · exact gprNumber_eq_reg dst hdstLt j hj (Component.reg.inj hm)
          · cases hm),
       fun p hp => (hst.2.1 p hp).of_gateByte_eq (hgbEq p.1),
       zf_preserved hst.2.2 hag (by simp)⟩,
      fun addr _ => hgbEq addr⟩
    simpa [LoadOp.effect, movR8Imm8Effect, LoadOp.bytes, immBytes, ← bv64_add_ofNat] using holds.rip
  | movR8Imm8Rex rex op imm =>
    simp only [SymState.step, Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.movR8Imm8Rex rex op imm) ok' atPC trivial run
    have hgbEq := noMem_external_eq extEq (by simp [LoadOp.effect, movR8Imm8Effect, writeBytes])
    let dst := gprNumber 0 (rexB rex.toBitVec) (opcodeReg op)
    have hdstLt : dst.toNat < 16 := gprNumber_lt16 _ _
    have hag := holds.agrees
    simp only [LoadOp.effect, movR8Imm8Effect, Effect.components, List.map, Write.component, Operand.component, List.nil_append, List.cons_append] at hag
    have hwrite : (Operand.reg dst : Operand 64).read u = mergeGPR 8 imm (s.GPR[dst.toNat]'(by omega)) := by
      have w := holds.writes; simp only [LoadOp.effect, movR8Imm8Effect, attempt_reg_eq, gpr_val_eq_fin s dst hdstLt] at w; exact w
    refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_,
      ⟨hst.1.set_of_effect hdstLt hwrite ((hst.1 ⟨dst.toNat, hdstLt⟩).setLow8 rfl) hag (fun j hj hm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with hm | hm
          · exact gprNumber_eq_reg dst hdstLt j hj (Component.reg.inj hm)
          · cases hm),
       fun p hp => (hst.2.1 p hp).of_gateByte_eq (hgbEq p.1),
       zf_preserved hst.2.2 hag (by simp)⟩,
      fun addr _ => hgbEq addr⟩
    simpa [LoadOp.effect, movR8Imm8Effect, LoadOp.bytes, immBytes, ← bv64_add_ofNat] using holds.rip
  | movR64R64 rex modrm =>
    simp only [SymState.step, Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.movR64R64 rex modrm) ok' atPC trivial run
    have hgbEq := noMem_external_eq extEq (by simp [LoadOp.effect, movR64R64Effect, writeBytes])
    let dst := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
    let src := gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)
    have hdstLt : dst.toNat < 16 := gprNumber_lt16 _ _
    have hsrcLt : src.toNat < 16 := gprNumber_lt16 _ _
    have hag := holds.agrees
    simp only [LoadOp.effect, movR64R64Effect, Effect.components, List.map, Write.component, Operand.component, List.nil_append, List.cons_append] at hag
    have hwrite : (Operand.reg dst : Operand 64).read u = s.GPR[src.toNat]'(by omega) := by
      have w := holds.writes; simp only [LoadOp.effect, movR64R64Effect, attempt_reg_eq, gpr_val_eq_fin s src hsrcLt] at w; exact w
    refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_,
      ⟨hst.1.set_of_effect hdstLt hwrite (hst.1 ⟨src.toNat, hsrcLt⟩) hag (fun j hj hm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with hm | hm
          · exact gprNumber_eq_reg dst hdstLt j hj (Component.reg.inj hm)
          · cases hm),
       fun p hp => (hst.2.1 p hp).of_gateByte_eq (hgbEq p.1),
       zf_preserved hst.2.2 hag (by simp)⟩,
      fun addr _ => hgbEq addr⟩
    simpa [LoadOp.effect, movR64R64Effect, LoadOp.bytes, ← bv64_add_ofNat] using holds.rip
  | movR32R32Rex rex modrm =>
    simp only [SymState.step, Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.movR32R32Rex rex modrm) ok' atPC trivial run
    have hgbEq := noMem_external_eq extEq (by simp [LoadOp.effect, movR32R32Effect, writeBytes])
    let dst := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
    let src := gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)
    have hdstLt : dst.toNat < 16 := gprNumber_lt16 _ _
    have hsrcLt : src.toNat < 16 := gprNumber_lt16 _ _
    have hag := holds.agrees
    simp only [LoadOp.effect, movR32R32Effect, Effect.components, List.map, Write.component, Operand.component, List.nil_append, List.cons_append] at hag
    have hwrite : (Operand.reg dst : Operand 64).read u = ((s.GPR[src.toNat]'(by omega)).setWidth 32).setWidth 64 := by
      have w := holds.writes; simp only [LoadOp.effect, movR32R32Effect, attempt_reg32_eq, gpr_val_eq_fin s src hsrcLt] at w; exact w
    refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_,
      ⟨hst.1.set_of_effect hdstLt hwrite (hst.1 ⟨src.toNat, hsrcLt⟩).zext32 hag (fun j hj hm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with hm | hm
          · exact gprNumber_eq_reg dst hdstLt j hj (Component.reg.inj hm)
          · cases hm),
       fun p hp => (hst.2.1 p hp).of_gateByte_eq (hgbEq p.1),
       zf_preserved hst.2.2 hag (by simp)⟩,
      fun addr _ => hgbEq addr⟩
    simpa [LoadOp.effect, movR32R32Effect, LoadOp.bytes, ← bv64_add_ofNat] using holds.rip
  | xorR32R32 modrm =>
    simp only [SymState.step] at hstep
    split at hstep
    · next heq =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl⟩ := hstep
      have hds : gprNumber 0 0 (modrmRm modrm) = gprNumber 0 0 (modrmReg modrm) := beq_iff_eq.mp heq
      obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.xorR32R32 modrm) ok' atPC trivial run
      have hgbEq := noMem_external_eq extEq (by simp [LoadOp.effect, xorR32R32Effect, writeBytes])
      let dst := gprNumber 0 0 (modrmRm modrm)
      have hdstLt : dst.toNat < 16 := gprNumber_lt16 _ _
      have hag := holds.agrees
      simp only [LoadOp.effect, xorR32R32Effect, Effect.components, List.map, Write.component, Operand.component, List.nil_append, List.cons_append] at hag
      have hwrite : (Operand.reg dst : Operand 64).read u = 0 := by
        have w := holds.writes; simp only [LoadOp.effect, xorR32R32Effect, ← hds, BitVec.xor_self] at w; exact w
      have hzf : zfHolds u (some true) := zfHolds_some <| by
        have hf := holds.flags; simp only [LoadOp.effect, xorR32R32Effect, ← hds, BitVec.xor_self,
          Effect.FlagsHold, StatusFlagsOutcome.Allows, xorFlags, FlagAllows] at hf
        exact hf.2.2.2.1
      refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_,
        ⟨hst.1.set_of_effect hdstLt hwrite rfl hag (fun j hj hm => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with hm | hm | hm
            · exact gprNumber_eq_reg dst hdstLt j hj (Component.reg.inj hm)
            · cases hm
            · cases hm),
         fun p hp => (hst.2.1 p hp).of_gateByte_eq (hgbEq p.1), hzf⟩,
        fun addr _ => hgbEq addr⟩
      simpa [LoadOp.effect, xorR32R32Effect, LoadOp.bytes, ← bv64_add_ofNat] using holds.rip
    · cases hstep
  | xorR32R32Rex rex modrm =>
    simp only [SymState.step] at hstep
    split at hstep
    · next heq =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl⟩ := hstep
      have hds : gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm) = gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm) := beq_iff_eq.mp heq
      obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.xorR32R32Rex rex modrm) ok' atPC trivial run
      have hgbEq := noMem_external_eq extEq (by simp [LoadOp.effect, xorR32R32Effect, writeBytes])
      let dst := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
      have hdstLt : dst.toNat < 16 := gprNumber_lt16 _ _
      have hag := holds.agrees
      simp only [LoadOp.effect, xorR32R32Effect, Effect.components, List.map, Write.component, Operand.component, List.nil_append, List.cons_append] at hag
      have hwrite : (Operand.reg dst : Operand 64).read u = 0 := by
        have w := holds.writes; simp only [LoadOp.effect, xorR32R32Effect, ← hds, BitVec.xor_self] at w; exact w
      have hzf : zfHolds u (some true) := zfHolds_some <| by
        have hf := holds.flags; simp only [LoadOp.effect, xorR32R32Effect, ← hds, BitVec.xor_self,
          Effect.FlagsHold, StatusFlagsOutcome.Allows, xorFlags, FlagAllows] at hf
        exact hf.2.2.2.1
      refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_,
        ⟨hst.1.set_of_effect hdstLt hwrite rfl hag (fun j hj hm => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with hm | hm | hm
            · exact gprNumber_eq_reg dst hdstLt j hj (Component.reg.inj hm)
            · cases hm
            · cases hm),
         fun p hp => (hst.2.1 p hp).of_gateByte_eq (hgbEq p.1), hzf⟩,
        fun addr _ => hgbEq addr⟩
      simpa [LoadOp.effect, xorR32R32Effect, LoadOp.bytes, ← bv64_add_ofNat] using holds.rip
    · cases hstep
  | testR32R32 modrm =>
    simp only [SymState.step] at hstep
    split at hstep
    · next heq =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl⟩ := hstep
      have hds : gprNumber 0 0 (modrmRm modrm) = gprNumber 0 0 (modrmReg modrm) := beq_iff_eq.mp heq
      obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.testR32R32 modrm) ok' atPC trivial run
      have hgbEq := noMem_external_eq extEq (by simp [LoadOp.effect, testR32R32Effect, writeBytes])
      let dst := gprNumber 0 0 (modrmRm modrm)
      have hdstLt : dst.toNat < 16 := gprNumber_lt16 _ _
      have hag := holds.agrees
      simp only [LoadOp.effect, testR32R32Effect, Effect.components, List.map, List.nil_append, List.cons_append] at hag
      have hzf : zfHolds u (match (st.regs.get dst.toNat).byte 0, (st.regs.get dst.toNat).byte 1,
            (st.regs.get dst.toNat).byte 2, (st.regs.get dst.toNat).byte 3 with
          | .lit b0, .lit b1, .lit b2, .lit b3 => some (b0 == 0 && b1 == 0 && b2 == 0 && b3 == 0)
          | _, _, _, _ => none) := by
        cases h0 : (st.regs.get dst.toNat).byte 0 <;>
        cases h1 : (st.regs.get dst.toNat).byte 1 <;>
        cases h2 : (st.regs.get dst.toNat).byte 2 <;>
        cases h3 : (st.regs.get dst.toNat).byte 3
        all_goals first | exact zfHolds_none u | (
          apply zfHolds_some
          have hf := holds.flags
          have hread : (Operand.reg (gprNumber 0 0 (modrmRm modrm)) : Operand 64).read s = s.GPR[dst.toNat]'(by omega) :=
            gpr_val_eq_fin s dst hdstLt
          simp only [LoadOp.effect, testR32R32Effect, ← hds, BitVec.and_self, attempt_reg32_eq,
            hread, Effect.FlagsHold, StatusFlagsOutcome.Allows, testFlags, FlagAllows] at hf
          have hzf0 := hf.2.2.2.1
          rw [bitVec32_eq_zero_iff_bytes] at hzf0
          have e0 := (hst.1 ⟨dst.toNat, hdstLt⟩).byte 0 (by decide); rw [h0] at e0
          have e1 := (hst.1 ⟨dst.toNat, hdstLt⟩).byte 1 (by decide); rw [h1] at e1
          have e2 := (hst.1 ⟨dst.toNat, hdstLt⟩).byte 2 (by decide); rw [h2] at e2
          have e3 := (hst.1 ⟨dst.toNat, hdstLt⟩).byte 3 (by decide); rw [h3] at e3
          rw [storedByte_setWidth32_of_64 _ 0 (by decide), storedByte_setWidth32_of_64 _ 1 (by decide),
            storedByte_setWidth32_of_64 _ 2 (by decide), storedByte_setWidth32_of_64 _ 3 (by decide)] at hzf0
          rw [e0, e1, e2, e3] at hzf0; exact hzf0)
      refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_,
        ⟨hst.1.pres_of_effect hag (fun j hm => by simp at hm),
         fun p hp => (hst.2.1 p hp).of_gateByte_eq (hgbEq p.1), hzf⟩,
        fun addr _ => hgbEq addr⟩
      simpa [LoadOp.effect, testR32R32Effect, LoadOp.bytes, ← bv64_add_ofNat] using holds.rip
    · cases hstep
  | testR64R64 rex modrm =>
    simp only [SymState.step] at hstep
    split at hstep
    · next heq =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl⟩ := hstep
      have hds : gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm) = gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm) := beq_iff_eq.mp heq
      obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.testR64R64 rex modrm) ok' atPC trivial run
      have hgbEq := noMem_external_eq extEq (by simp [LoadOp.effect, testR64R64Effect, writeBytes])
      let dst := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
      have hdstLt : dst.toNat < 16 := gprNumber_lt16 _ _
      have hag := holds.agrees
      simp only [LoadOp.effect, testR64R64Effect, Effect.components, List.map, List.nil_append, List.cons_append] at hag
      have hzf : zfHolds u (match st.regs.get dst.toNat with | .const64 v => some (v == 0) | _ => none) := by
        cases hg : st.regs.get dst.toNat with
        | unk => exact zfHolds_none u
        | bytes8 _ _ _ _ _ _ _ _ => exact zfHolds_none u
        | const64 v =>
          apply zfHolds_some
          have hv := hst.1 ⟨dst.toNat, hdstLt⟩; rw [hg] at hv
          change s.GPR[dst.toNat]'(by omega) = v at hv
          have hf := holds.flags
          have hread : (Operand.reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) : Operand 64).read s = s.GPR[dst.toNat]'(by omega) :=
            gpr_val_eq_fin s dst hdstLt
          simp only [LoadOp.effect, testR64R64Effect, ← hds, BitVec.and_self, attempt_reg_eq,
            hread, Effect.FlagsHold, StatusFlagsOutcome.Allows, testFlags, FlagAllows] at hf
          have hzf0 := hf.2.2.2.1; rw [hv] at hzf0; exact hzf0
      refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_,
        ⟨hst.1.pres_of_effect hag (fun j hm => by simp at hm),
         fun p hp => (hst.2.1 p hp).of_gateByte_eq (hgbEq p.1), hzf⟩,
        fun addr _ => hgbEq addr⟩
      simpa [LoadOp.effect, testR64R64Effect, LoadOp.bytes, ← bv64_add_ofNat] using holds.rip
    · cases hstep
  | testR8R8 modrm =>
    simp only [SymState.step] at hstep
    split at hstep
    · next heq =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl⟩ := hstep
      have hds : gprNumber 0 0 (modrmRm modrm) = gprNumber 0 0 (modrmReg modrm) := beq_iff_eq.mp heq
      obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.testR8R8 modrm) ok' atPC trivial run
      have hgbEq := noMem_external_eq extEq (by simp [LoadOp.effect, testR8R8Effect, writeBytes])
      let dst := gprNumber 0 0 (modrmRm modrm)
      have hdstLt : dst.toNat < 16 := gprNumber_lt16 _ _
      have hag := holds.agrees
      simp only [LoadOp.effect, testR8R8Effect, Effect.components, List.map, List.nil_append, List.cons_append] at hag
      have hzf : zfHolds u (match (st.regs.get dst.toNat).byte 0 with | .lit b => some (b == 0) | _ => none) := by
        cases hg : (st.regs.get dst.toNat).byte 0 with
        | unk => exact zfHolds_none u
        | buf _ _ => exact zfHolds_none u
        | lit b =>
          apply zfHolds_some
          have hb := (hst.1 ⟨dst.toNat, hdstLt⟩).byte 0 (by decide); rw [hg] at hb
          have hf := holds.flags
          have hread : (Operand.reg (gprNumber 0 0 (modrmRm modrm)) : Operand 64).read s = s.GPR[dst.toNat]'(by omega) :=
            gpr_val_eq_fin s dst hdstLt
          simp only [LoadOp.effect, testR8R8Effect, ← hds, BitVec.and_self, attempt_reg8_eq,
            hread, Effect.FlagsHold, StatusFlagsOutcome.Allows, testFlags, FlagAllows] at hf
          have hzf0 := hf.2.2.2.1
          rw [← storedByte_zero_eq_setWidth8, hb] at hzf0
          have hbeq : (b.toBitVec == (0 : BitVec 8)) = (b == 0) := by
            cases h : (b == 0)
            · simp only [beq_eq_false_iff_ne] at h ⊢; intro he; exact h (UInt8.eq_of_toBitVec_eq he)
            · simp only [beq_iff_eq] at h; subst h; rfl
          rwa [hbeq] at hzf0
      refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_,
        ⟨hst.1.pres_of_effect hag (fun j hm => by simp at hm),
         fun p hp => (hst.2.1 p hp).of_gateByte_eq (hgbEq p.1), hzf⟩,
        fun addr _ => hgbEq addr⟩
      simpa [LoadOp.effect, testR8R8Effect, LoadOp.bytes, ← bv64_add_ofNat] using holds.rip
    · cases hstep
  | testR8R8Rex rex modrm =>
    simp only [SymState.step] at hstep
    split at hstep
    · next heq =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl⟩ := hstep
      have hds : gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm) = gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm) := beq_iff_eq.mp heq
      obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.testR8R8Rex rex modrm) ok' atPC trivial run
      have hgbEq := noMem_external_eq extEq (by simp [LoadOp.effect, testR8R8Effect, writeBytes])
      let dst := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
      have hdstLt : dst.toNat < 16 := gprNumber_lt16 _ _
      have hag := holds.agrees
      simp only [LoadOp.effect, testR8R8Effect, Effect.components, List.map, List.nil_append, List.cons_append] at hag
      have hzf : zfHolds u (match (st.regs.get dst.toNat).byte 0 with | .lit b => some (b == 0) | _ => none) := by
        cases hg : (st.regs.get dst.toNat).byte 0 with
        | unk => exact zfHolds_none u
        | buf _ _ => exact zfHolds_none u
        | lit b =>
          apply zfHolds_some
          have hb := (hst.1 ⟨dst.toNat, hdstLt⟩).byte 0 (by decide); rw [hg] at hb
          have hf := holds.flags
          have hread : (Operand.reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) : Operand 64).read s = s.GPR[dst.toNat]'(by omega) :=
            gpr_val_eq_fin s dst hdstLt
          simp only [LoadOp.effect, testR8R8Effect, ← hds, BitVec.and_self, attempt_reg8_eq,
            hread, Effect.FlagsHold, StatusFlagsOutcome.Allows, testFlags, FlagAllows] at hf
          have hzf0 := hf.2.2.2.1
          rw [← storedByte_zero_eq_setWidth8, hb] at hzf0
          have hbeq : (b.toBitVec == (0 : BitVec 8)) = (b == 0) := by
            cases h : (b == 0)
            · simp only [beq_eq_false_iff_ne] at h ⊢; intro he; exact h (UInt8.eq_of_toBitVec_eq he)
            · simp only [beq_iff_eq] at h; subst h; rfl
          rwa [hbeq] at hzf0
      refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_,
        ⟨hst.1.pres_of_effect hag (fun j hm => by simp at hm),
         fun p hp => (hst.2.1 p hp).of_gateByte_eq (hgbEq p.1), hzf⟩,
        fun addr _ => hgbEq addr⟩
      simpa [LoadOp.effect, testR8R8Effect, LoadOp.bytes, ← bv64_add_ofNat] using holds.rip
    · cases hstep
  | setccR8 cc modrm =>
    simp only [SymState.step] at hstep
    split at hstep
    · next hcc =>
      have hcc5 : cc = 5 := beq_iff_eq.mp hcc
      subst hcc5
      obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.setccR8 5 modrm) ok' atPC trivial run
      have hgbEq := noMem_external_eq extEq (by simp [LoadOp.effect, atFlags, setccR8Effect, writeBytes])
      let dst := gprNumber 0 0 (modrmRm modrm)
      have hdstLt : dst.toNat < 16 := gprNumber_lt16 _ _
      have hag := holds.agrees
      simp only [LoadOp.effect, atFlags, setccR8Effect, Effect.components, List.map, Write.component, Operand.component, List.nil_append, List.cons_append] at hag
      have hcond : condHolds 5 (StatusFlags.ofRFLAGS (attemptState s i.bits).RFLAGS) = !(StatusFlags.ofRFLAGS s.RFLAGS).ZF := rfl
      have hwrite : (Operand.reg dst : Operand 64).read u =
          mergeGPR 8 (if !(StatusFlags.ofRFLAGS s.RFLAGS).ZF then 1 else 0) (s.GPR[dst.toNat]'(by omega)) := by
        have w := holds.writes; simp only [LoadOp.effect, atFlags, setccR8Effect, hcond, attempt_reg_eq, gpr_val_eq_fin s dst hdstLt] at w; exact w
      cases hzfEq : st.zf with
      | none =>
        rw [hzfEq] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_,
          ⟨hst.1.set_of_effect hdstLt hwrite ((hst.1 ⟨dst.toNat, hdstLt⟩).setLow8 trivial) hag (fun j hj hm => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with hm | hm
              · exact gprNumber_eq_reg dst hdstLt j hj (Component.reg.inj hm)
              · cases hm),
           fun p hp => (hst.2.1 p hp).of_gateByte_eq (hgbEq p.1), zfHolds_none u⟩,
          fun addr _ => hgbEq addr⟩
        simpa [LoadOp.effect, atFlags, setccR8Effect, LoadOp.bytes, ← bv64_add_ofNat] using holds.rip
      | some z =>
        rw [hzfEq] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        have hz : (StatusFlags.ofRFLAGS s.RFLAGS).ZF = z := hst.2.2 z hzfEq
        have hb : SymByte.ByteHolds env (UInt8.ofNat (if !(StatusFlags.ofRFLAGS s.RFLAGS).ZF then (1 : BitVec 8) else 0).toNat)
            (.lit (if !z then 1 else 0)) := by rw [hz]; cases z <;> rfl
        refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_,
          ⟨hst.1.set_of_effect hdstLt hwrite ((hst.1 ⟨dst.toNat, hdstLt⟩).setLow8 hb) hag (fun j hj hm => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with hm | hm
              · exact gprNumber_eq_reg dst hdstLt j hj (Component.reg.inj hm)
              · cases hm),
           fun p hp => (hst.2.1 p hp).of_gateByte_eq (hgbEq p.1),
           by rw [← hzfEq]; exact zf_preserved hst.2.2 hag (by simp)⟩,
          fun addr _ => hgbEq addr⟩
        simpa [LoadOp.effect, atFlags, setccR8Effect, LoadOp.bytes, ← bv64_add_ofNat] using holds.rip
    · cases hstep
  | setccR8Rex cc rex modrm =>
    simp only [SymState.step] at hstep
    split at hstep
    · next hcc =>
      have hcc5 : cc = 5 := beq_iff_eq.mp hcc
      subst hcc5
      obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.setccR8Rex 5 rex modrm) ok' atPC trivial run
      have hgbEq := noMem_external_eq extEq (by simp [LoadOp.effect, atFlags, setccR8Effect, writeBytes])
      let dst := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
      have hdstLt : dst.toNat < 16 := gprNumber_lt16 _ _
      have hag := holds.agrees
      simp only [LoadOp.effect, atFlags, setccR8Effect, Effect.components, List.map, Write.component, Operand.component, List.nil_append, List.cons_append] at hag
      have hcond : condHolds 5 (StatusFlags.ofRFLAGS (attemptState s i.bits).RFLAGS) = !(StatusFlags.ofRFLAGS s.RFLAGS).ZF := rfl
      have hwrite : (Operand.reg dst : Operand 64).read u =
          mergeGPR 8 (if !(StatusFlags.ofRFLAGS s.RFLAGS).ZF then 1 else 0) (s.GPR[dst.toNat]'(by omega)) := by
        have w := holds.writes; simp only [LoadOp.effect, atFlags, setccR8Effect, hcond, attempt_reg_eq, gpr_val_eq_fin s dst hdstLt] at w; exact w
      cases hzfEq : st.zf with
      | none =>
        rw [hzfEq] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_,
          ⟨hst.1.set_of_effect hdstLt hwrite ((hst.1 ⟨dst.toNat, hdstLt⟩).setLow8 trivial) hag (fun j hj hm => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with hm | hm
              · exact gprNumber_eq_reg dst hdstLt j hj (Component.reg.inj hm)
              · cases hm),
           fun p hp => (hst.2.1 p hp).of_gateByte_eq (hgbEq p.1), zfHolds_none u⟩,
          fun addr _ => hgbEq addr⟩
        simpa [LoadOp.effect, atFlags, setccR8Effect, LoadOp.bytes, ← bv64_add_ofNat] using holds.rip
      | some z =>
        rw [hzfEq] at hstep; simp only [Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        have hz : (StatusFlags.ofRFLAGS s.RFLAGS).ZF = z := hst.2.2 z hzfEq
        have hb : SymByte.ByteHolds env (UInt8.ofNat (if !(StatusFlags.ofRFLAGS s.RFLAGS).ZF then (1 : BitVec 8) else 0).toNat)
            (.lit (if !z then 1 else 0)) := by rw [hz]; cases z <;> rfl
        refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_,
          ⟨hst.1.set_of_effect hdstLt hwrite ((hst.1 ⟨dst.toNat, hdstLt⟩).setLow8 hb) hag (fun j hj hm => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with hm | hm
              · exact gprNumber_eq_reg dst hdstLt j hj (Component.reg.inj hm)
              · cases hm),
           fun p hp => (hst.2.1 p hp).of_gateByte_eq (hgbEq p.1),
           by rw [← hzfEq]; exact zf_preserved hst.2.2 hag (by simp)⟩,
          fun addr _ => hgbEq addr⟩
        simpa [LoadOp.effect, atFlags, setccR8Effect, LoadOp.bytes, ← bv64_add_ofNat] using holds.rip
    · cases hstep
  | orR8R8 modrm =>
    simp only [SymState.step] at hstep
    obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.orR8R8 modrm) ok' atPC trivial run
    have hgbEq := noMem_external_eq extEq (by simp [LoadOp.effect, orR8R8Effect, writeBytes])
    let dst := gprNumber 0 0 (modrmRm modrm)
    let src := gprNumber 0 0 (modrmReg modrm)
    have hdstLt : dst.toNat < 16 := gprNumber_lt16 _ _
    have hsrcLt : src.toNat < 16 := gprNumber_lt16 _ _
    have hag := holds.agrees
    simp only [LoadOp.effect, orR8R8Effect, Effect.components, List.map, Write.component, Operand.component, List.nil_append, List.cons_append] at hag
    have hwrite : (Operand.reg dst : Operand 64).read u =
        mergeGPR 8 (((s.GPR[dst.toNat]'(by omega)).setWidth 8) ||| ((s.GPR[src.toNat]'(by omega)).setWidth 8))
          (s.GPR[dst.toNat]'(by omega)) := by
      have w := holds.writes; simp only [LoadOp.effect, orR8R8Effect, attempt_reg8_eq, attempt_reg_eq,
        gpr_val_eq_fin s dst hdstLt, gpr_val_eq_fin s src hsrcLt] at w; exact w
    split at hstep
    · next b1 b2 hb1 hb2 =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl⟩ := hstep
      have e1 := (hst.1 ⟨dst.toNat, hdstLt⟩).byte 0 (by decide); rw [hb1] at e1
      have e2 := (hst.1 ⟨src.toNat, hsrcLt⟩).byte 0 (by decide); rw [hb2] at e2
      have hv1 : (s.GPR[dst.toNat]'(by omega)).setWidth 8 = b1.toBitVec := by rw [← storedByte_zero_eq_setWidth8, e1]
      have hv2 : (s.GPR[src.toNat]'(by omega)).setWidth 8 = b2.toBitVec := by rw [← storedByte_zero_eq_setWidth8, e2]
      have hor : (b1.toBitVec ||| b2.toBitVec) = (b1 ||| b2).toBitVec := rfl
      have hres : UInt8.ofNat (b1 ||| b2).toBitVec.toNat = b1 ||| b2 := by
        apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (UInt8.ofNat (b1 ||| b2).toNat).toNat = (b1 ||| b2).toNat
        simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (b1 ||| b2).toBitVec.isLt]
      have hzf : zfHolds u (some ((b1 ||| b2) == 0)) := zfHolds_some <| by
        have hf := holds.flags
        have hread1 : (Operand.reg (gprNumber 0 0 (modrmRm modrm)) : Operand 64).read s = s.GPR[dst.toNat]'(by omega) :=
          gpr_val_eq_fin s dst hdstLt
        have hread2 : (Operand.reg (gprNumber 0 0 (modrmReg modrm)) : Operand 64).read s = s.GPR[src.toNat]'(by omega) :=
          gpr_val_eq_fin s src hsrcLt
        simp only [LoadOp.effect, orR8R8Effect, attempt_reg8_eq, hread1, hread2,
          hv1, hv2, hor, Effect.FlagsHold, StatusFlagsOutcome.Allows, orFlags, FlagAllows] at hf
        have hzf0 := hf.2.2.2.1
        have hbeq : ((b1 ||| b2).toBitVec == (0 : BitVec 8)) = ((b1 ||| b2) == 0) := by
          cases h : ((b1 ||| b2) == 0)
          · simp only [beq_eq_false_iff_ne] at h ⊢; intro he; exact h (UInt8.eq_of_toBitVec_eq he)
          · simp only [beq_iff_eq] at h; rw [h]; rfl
        rwa [hbeq] at hzf0
      refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_,
        ⟨hst.1.set_of_effect hdstLt hwrite ((hst.1 ⟨dst.toNat, hdstLt⟩).setLow8 (by rw [hv1, hv2, hor]; exact hres)) hag (fun j hj hm => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with hm | hm | hm
            · exact gprNumber_eq_reg dst hdstLt j hj (Component.reg.inj hm)
            · cases hm
            · cases hm),
         fun p hp => (hst.2.1 p hp).of_gateByte_eq (hgbEq p.1), hzf⟩,
        fun addr _ => hgbEq addr⟩
      simpa [LoadOp.effect, orR8R8Effect, LoadOp.bytes, ← bv64_add_ofNat] using holds.rip
    · simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl⟩ := hstep
      refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_,
        ⟨hst.1.set_of_effect hdstLt hwrite ((hst.1 ⟨dst.toNat, hdstLt⟩).setLow8 trivial) hag (fun j hj hm => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with hm | hm | hm
            · exact gprNumber_eq_reg dst hdstLt j hj (Component.reg.inj hm)
            · cases hm
            · cases hm),
         fun p hp => (hst.2.1 p hp).of_gateByte_eq (hgbEq p.1), zfHolds_none u⟩,
        fun addr _ => hgbEq addr⟩
      simpa [LoadOp.effect, orR8R8Effect, LoadOp.bytes, ← bv64_add_ofNat] using holds.rip
  | orR8R8Rex rex modrm =>
    simp only [SymState.step] at hstep
    obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.orR8R8Rex rex modrm) ok' atPC trivial run
    have hgbEq := noMem_external_eq extEq (by simp [LoadOp.effect, orR8R8Effect, writeBytes])
    let dst := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
    let src := gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)
    have hdstLt : dst.toNat < 16 := gprNumber_lt16 _ _
    have hsrcLt : src.toNat < 16 := gprNumber_lt16 _ _
    have hag := holds.agrees
    simp only [LoadOp.effect, orR8R8Effect, Effect.components, List.map, Write.component, Operand.component, List.nil_append, List.cons_append] at hag
    have hwrite : (Operand.reg dst : Operand 64).read u =
        mergeGPR 8 (((s.GPR[dst.toNat]'(by omega)).setWidth 8) ||| ((s.GPR[src.toNat]'(by omega)).setWidth 8))
          (s.GPR[dst.toNat]'(by omega)) := by
      have w := holds.writes; simp only [LoadOp.effect, orR8R8Effect, attempt_reg8_eq, attempt_reg_eq,
        gpr_val_eq_fin s dst hdstLt, gpr_val_eq_fin s src hsrcLt] at w; exact w
    split at hstep
    · next b1 b2 hb1 hb2 =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl⟩ := hstep
      have e1 := (hst.1 ⟨dst.toNat, hdstLt⟩).byte 0 (by decide); rw [hb1] at e1
      have e2 := (hst.1 ⟨src.toNat, hsrcLt⟩).byte 0 (by decide); rw [hb2] at e2
      have hv1 : (s.GPR[dst.toNat]'(by omega)).setWidth 8 = b1.toBitVec := by rw [← storedByte_zero_eq_setWidth8, e1]
      have hv2 : (s.GPR[src.toNat]'(by omega)).setWidth 8 = b2.toBitVec := by rw [← storedByte_zero_eq_setWidth8, e2]
      have hor : (b1.toBitVec ||| b2.toBitVec) = (b1 ||| b2).toBitVec := rfl
      have hres : UInt8.ofNat (b1 ||| b2).toBitVec.toNat = b1 ||| b2 := by
        apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (UInt8.ofNat (b1 ||| b2).toNat).toNat = (b1 ||| b2).toNat
        simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (b1 ||| b2).toBitVec.isLt]
      have hzf : zfHolds u (some ((b1 ||| b2) == 0)) := zfHolds_some <| by
        have hf := holds.flags
        have hread1 : (Operand.reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) : Operand 64).read s = s.GPR[dst.toNat]'(by omega) :=
          gpr_val_eq_fin s dst hdstLt
        have hread2 : (Operand.reg (gprNumber 0 (rexR rex.toBitVec) (modrmReg modrm)) : Operand 64).read s = s.GPR[src.toNat]'(by omega) :=
          gpr_val_eq_fin s src hsrcLt
        simp only [LoadOp.effect, orR8R8Effect, attempt_reg8_eq, hread1, hread2,
          hv1, hv2, hor, Effect.FlagsHold, StatusFlagsOutcome.Allows, orFlags, FlagAllows] at hf
        have hzf0 := hf.2.2.2.1
        have hbeq : ((b1 ||| b2).toBitVec == (0 : BitVec 8)) = ((b1 ||| b2) == 0) := by
          cases h : ((b1 ||| b2) == 0)
          · simp only [beq_eq_false_iff_ne] at h ⊢; intro he; exact h (UInt8.eq_of_toBitVec_eq he)
          · simp only [beq_iff_eq] at h; rw [h]; rfl
        rwa [hbeq] at hzf0
      refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_,
        ⟨hst.1.set_of_effect hdstLt hwrite ((hst.1 ⟨dst.toNat, hdstLt⟩).setLow8 (by rw [hv1, hv2, hor]; exact hres)) hag (fun j hj hm => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with hm | hm | hm
            · exact gprNumber_eq_reg dst hdstLt j hj (Component.reg.inj hm)
            · cases hm
            · cases hm),
         fun p hp => (hst.2.1 p hp).of_gateByte_eq (hgbEq p.1), hzf⟩,
        fun addr _ => hgbEq addr⟩
      simpa [LoadOp.effect, orR8R8Effect, LoadOp.bytes, ← bv64_add_ofNat] using holds.rip
    · simp only [Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, rfl⟩ := hstep
      refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_,
        ⟨hst.1.set_of_effect hdstLt hwrite ((hst.1 ⟨dst.toNat, hdstLt⟩).setLow8 trivial) hag (fun j hj hm => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with hm | hm | hm
            · exact gprNumber_eq_reg dst hdstLt j hj (Component.reg.inj hm)
            · cases hm
            · cases hm),
         fun p hp => (hst.2.1 p hp).of_gateByte_eq (hgbEq p.1), zfHolds_none u⟩,
        fun addr _ => hgbEq addr⟩
      simpa [LoadOp.effect, orR8R8Effect, LoadOp.bytes, ← bv64_add_ofNat] using holds.rip
  | cmpM8Imm8 am imm =>
    simp only [SymState.step] at hstep
    cases hev : evalAddrMode st.regs am (BitVec.ofNat 64 pc + BitVec.ofNat 64 (LoadOp.cmpM8Imm8 am imm).bytes.length) with
    | none => rw [hev] at hstep; cases hstep
    | some a =>
      rw [hev] at hstep; dsimp only at hstep
      cases hbssB : inBssB a 1 with
      | false => rw [hbssB] at hstep; cases hstep
      | true =>
        rw [hbssB] at hstep; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        simp only [inBssB, Bool.and_eq_true, decide_eq_true_eq] at hbssB
        have haddr : am.addr s (BitVec.ofNat 64 pc + BitVec.ofNat 64 (3 + am.tail.length)) = a := by
          have := evalAddrMode_sound hst.1 hev; rwa [loadOp_bytes_len_cmpM8Imm8] at this
        obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.cmpM8Imm8 am imm)
          ok' atPC (by change 0x408000 ≤ _ ∧ _ ≤ 0x554728; rw [haddr]; exact hbssB) run
        have hgbEq := noMem_external_eq extEq (by simp [LoadOp.effect, cmpM8Imm8Effect, writeBytes])
        have hag := holds.agrees
        simp only [LoadOp.effect, cmpM8Imm8Effect, Effect.components, List.map, List.nil_append, List.cons_append] at hag
        have hzf : zfHolds u (match st.mem.get a.toNat with | .lit b => some (b == imm) | _ => none) := by
          cases hg : st.mem.get a.toNat with
          | unk => exact zfHolds_none u
          | buf _ _ => exact zfHolds_none u
          | lit b =>
            apply zfHolds_some
            have hmb := read_mem_byte_holds m active hst (a := a) (n := 8) 0 (by decide) (by omega) (by omega)
            simp only [Nat.add_zero, hg] at hmb
            have hval : memLoad s.external a 8 = b.toBitVec := by
              apply BitVec.eq_of_toNat_eq
              have := congrArg UInt8.toNat hmb
              change (memLoad s.external a 8).toNat % 256 = b.toNat at this
              rw [Nat.mod_eq_of_lt (memLoad s.external a 8).isLt] at this
              exact this
            have hf := holds.flags
            have haddrAtt : am.addr (attemptState s i.bits) (BitVec.ofNat 64 pc + BitVec.ofNat 64 (3 + am.tail.length)) = a := haddr
            simp only [LoadOp.effect, cmpM8Imm8Effect, haddrAtt, Effect.FlagsHold, StatusFlagsOutcome.Allows,
              StatusFlagsOutcome.ofStatusFlags, FlagAllows, cmpSpec_zf] at hf
            have hzf0 := hf.2.2.2.1
            change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (memLoad s.external a 8 == imm.toBitVec) at hzf0
            rw [hval] at hzf0
            have hbeq : (b.toBitVec == imm.toBitVec) = (b == imm) := by
              cases h : (b == imm)
              · simp only [beq_eq_false_iff_ne] at h ⊢; intro he; exact h (UInt8.eq_of_toBitVec_eq he)
              · simp only [beq_iff_eq] at h; subst h; simp
            rwa [hbeq] at hzf0
        refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_,
          ⟨hst.1.pres_of_effect hag (fun j hm => by simp at hm),
           fun p hp => (hst.2.1 p hp).of_gateByte_eq (hgbEq p.1), hzf⟩,
          fun addr _ => hgbEq addr⟩
        simpa [LoadOp.effect, cmpM8Imm8Effect, loadOp_bytes_len_cmpM8Imm8, ← bv64_add_ofNat] using holds.rip
  | cmpM64Imm8 rex am imm =>
    simp only [SymState.step] at hstep
    cases hev : evalAddrMode st.regs am (BitVec.ofNat 64 pc + BitVec.ofNat 64 (LoadOp.cmpM64Imm8 rex am imm).bytes.length) with
    | none => rw [hev] at hstep; cases hstep
    | some a =>
      rw [hev] at hstep; dsimp only at hstep
      cases hbssB : inBssB a 8 with
      | false => rw [hbssB] at hstep; cases hstep
      | true =>
        rw [hbssB] at hstep; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        simp only [inBssB, Bool.and_eq_true, decide_eq_true_eq] at hbssB
        have haddr : am.addr s (BitVec.ofNat 64 pc + BitVec.ofNat 64 (4 + am.tail.length)) = a := by
          have := evalAddrMode_sound hst.1 hev; rwa [loadOp_bytes_len_cmpM64Imm8] at this
        obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.cmpM64Imm8 rex am imm)
          ok' atPC (by change 0x408000 ≤ _ ∧ _ ≤ 0x554728; rw [haddr]; exact hbssB) run
        have hgbEq := noMem_external_eq extEq (by simp [LoadOp.effect, cmpMImm8Effect, writeBytes])
        have hag := holds.agrees
        simp only [LoadOp.effect, cmpMImm8Effect, Effect.components, List.map, List.nil_append, List.cons_append] at hag
        have hzf : zfHolds u (match st.mem.get a.toNat, st.mem.get (a.toNat + 1),
              st.mem.get (a.toNat + 2), st.mem.get (a.toNat + 3),
              st.mem.get (a.toNat + 4), st.mem.get (a.toNat + 5),
              st.mem.get (a.toNat + 6), st.mem.get (a.toNat + 7) with
            | .lit b0, .lit b1, .lit b2, .lit b3, .lit b4, .lit b5, .lit b6, .lit b7 =>
              some (packBytes64 b0 b1 b2 b3 b4 b5 b6 b7 == imm.signExtend 64)
            | _, _, _, _, _, _, _, _ => none) := by
          intro zb hzb
          split at hzb
          · next b0 b1 b2 b3 b4 b5 b6 b7 h0 h1 h2 h3 h4 h5 h6 h7 =>
            cases hzb
            have e0 := read_mem_byte_holds m active hst (a := a) (n := 64) 0 (by decide) (by omega) (by omega); simp only [Nat.add_zero, h0] at e0
            have e1 := read_mem_byte_holds m active hst (a := a) (n := 64) 1 (by decide) (by omega) (by omega); rw [h1] at e1
            have e2 := read_mem_byte_holds m active hst (a := a) (n := 64) 2 (by decide) (by omega) (by omega); rw [h2] at e2
            have e3 := read_mem_byte_holds m active hst (a := a) (n := 64) 3 (by decide) (by omega) (by omega); rw [h3] at e3
            have e4 := read_mem_byte_holds m active hst (a := a) (n := 64) 4 (by decide) (by omega) (by omega); rw [h4] at e4
            have e5 := read_mem_byte_holds m active hst (a := a) (n := 64) 5 (by decide) (by omega) (by omega); rw [h5] at e5
            have e6 := read_mem_byte_holds m active hst (a := a) (n := 64) 6 (by decide) (by omega) (by omega); rw [h6] at e6
            have e7 := read_mem_byte_holds m active hst (a := a) (n := 64) 7 (by decide) (by omega) (by omega); rw [h7] at e7
            have hval : memLoad s.external a 64 = packBytes64 b0 b1 b2 b3 b4 b5 b6 b7 :=
              eq_packBytes64 e0 e1 e2 e3 e4 e5 e6 e7
            have hf := holds.flags
            have haddrAtt : am.addr (attemptState s i.bits) (BitVec.ofNat 64 pc + BitVec.ofNat 64 (4 + am.tail.length)) = a := haddr
            simp only [LoadOp.effect, cmpMImm8Effect, haddrAtt, Effect.FlagsHold, StatusFlagsOutcome.Allows,
              StatusFlagsOutcome.ofStatusFlags, FlagAllows, cmpSpec_zf] at hf
            have hzf0 := hf.2.2.2.1
            change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (memLoad s.external a 64 == imm.signExtend 64) at hzf0
            rwa [hval] at hzf0
          · cases hzb
        refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_,
          ⟨hst.1.pres_of_effect hag (fun j hm => by simp at hm),
           fun p hp => (hst.2.1 p hp).of_gateByte_eq (hgbEq p.1), hzf⟩,
          fun addr _ => hgbEq addr⟩
        simpa [LoadOp.effect, cmpMImm8Effect, loadOp_bytes_len_cmpM64Imm8, ← bv64_add_ofNat] using holds.rip
  | cmpAlImm8 imm =>
    simp only [SymState.step, Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.cmpAlImm8 imm) ok' atPC trivial run
    have hgbEq := noMem_external_eq extEq (by simp [LoadOp.effect, cmpAlImm8Effect, writeBytes])
    have hag := holds.agrees
    simp only [LoadOp.effect, cmpAlImm8Effect, Effect.components, List.map, List.nil_append, List.cons_append] at hag
    have hzf : zfHolds u (match (st.regs.get 0).byte 0 with | .lit b => some (b == UInt8.ofNat imm.toNat) | _ => none) := by
      cases hg : (st.regs.get 0).byte 0 with
      | unk => exact zfHolds_none u
      | buf _ _ => exact zfHolds_none u
      | lit b =>
        apply zfHolds_some
        have hb := (hst.1 ⟨0, by decide⟩).byte 0 (by decide); rw [hg] at hb
        have hf := holds.flags
        simp only [LoadOp.effect, cmpAlImm8Effect, attempt_reg8_eq, gpr_val_eq_fin s 0 (by decide),
          show (0 : BitVec 5).toNat = 0 from rfl,
          Effect.FlagsHold, StatusFlagsOutcome.Allows, StatusFlagsOutcome.ofStatusFlags, FlagAllows, cmpSpec_zf] at hf
        have hzf0 := hf.2.2.2.1
        rw [← storedByte_zero_eq_setWidth8, hb] at hzf0
        have himm : imm.signExtend 8 = (UInt8.ofNat imm.toNat).toBitVec := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.signExtend, Nat.mod_eq_of_lt imm.isLt]
        rw [himm] at hzf0
        have hbeq : (b.toBitVec == (UInt8.ofNat imm.toNat).toBitVec) = (b == UInt8.ofNat imm.toNat) := by
          cases h : (b == UInt8.ofNat imm.toNat)
          · simp only [beq_eq_false_iff_ne] at h ⊢; intro he; exact h (UInt8.eq_of_toBitVec_eq he)
          · simp only [beq_iff_eq] at h; rw [h]; simp
        rwa [hbeq] at hzf0
    refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_,
      ⟨hst.1.pres_of_effect hag (fun j hm => by simp at hm),
       fun p hp => (hst.2.1 p hp).of_gateByte_eq (hgbEq p.1), hzf⟩,
      fun addr _ => hgbEq addr⟩
    simpa [LoadOp.effect, cmpAlImm8Effect, LoadOp.bytes, immBytes, ← bv64_add_ofNat] using holds.rip
  | cmpR8Imm8Rex rex modrm imm =>
    simp only [SymState.step, Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.cmpR8Imm8Rex rex modrm imm) ok' atPC trivial run
    have hgbEq := noMem_external_eq extEq (by simp [LoadOp.effect, cmpR8Imm8Effect, writeBytes])
    let dst := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
    have hdstLt : dst.toNat < 16 := gprNumber_lt16 _ _
    have hag := holds.agrees
    simp only [LoadOp.effect, cmpR8Imm8Effect, Effect.components, List.map, List.nil_append, List.cons_append] at hag
    have hzf : zfHolds u (match (st.regs.get dst.toNat).byte 0 with | .lit b => some (b == UInt8.ofNat imm.toNat) | _ => none) := by
      cases hg : (st.regs.get dst.toNat).byte 0 with
      | unk => exact zfHolds_none u
      | buf _ _ => exact zfHolds_none u
      | lit b =>
        apply zfHolds_some
        have hb := (hst.1 ⟨dst.toNat, hdstLt⟩).byte 0 (by decide); rw [hg] at hb
        have hf := holds.flags
        have hread : (Operand.reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) : Operand 64).read s = s.GPR[dst.toNat]'(by omega) :=
          gpr_val_eq_fin s dst hdstLt
        simp only [LoadOp.effect, cmpR8Imm8Effect, attempt_reg8_eq, hread,
          Effect.FlagsHold, StatusFlagsOutcome.Allows, StatusFlagsOutcome.ofStatusFlags, FlagAllows, cmpSpec_zf] at hf
        have hzf0 := hf.2.2.2.1
        rw [← storedByte_zero_eq_setWidth8, hb] at hzf0
        have himm : imm.signExtend 8 = (UInt8.ofNat imm.toNat).toBitVec := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.signExtend, Nat.mod_eq_of_lt imm.isLt]
        rw [himm] at hzf0
        have hbeq : (b.toBitVec == (UInt8.ofNat imm.toNat).toBitVec) = (b == UInt8.ofNat imm.toNat) := by
          cases h : (b == UInt8.ofNat imm.toNat)
          · simp only [beq_eq_false_iff_ne] at h ⊢; intro he; exact h (UInt8.eq_of_toBitVec_eq he)
          · simp only [beq_iff_eq] at h; rw [h]; simp
        rwa [hbeq] at hzf0
    refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_,
      ⟨hst.1.pres_of_effect hag (fun j hm => by simp at hm),
       fun p hp => (hst.2.1 p hp).of_gateByte_eq (hgbEq p.1), hzf⟩,
      fun addr _ => hgbEq addr⟩
    simpa [LoadOp.effect, cmpR8Imm8Effect, LoadOp.bytes, immBytes, ← bv64_add_ofNat] using holds.rip
  | cmpR64Imm8 rex modrm imm =>
    simp only [SymState.step, Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.cmpR64Imm8 rex modrm imm) ok' atPC trivial run
    have hgbEq := noMem_external_eq extEq (by simp [LoadOp.effect, cmpR64Imm8Effect, writeBytes])
    let dst := gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)
    have hdstLt : dst.toNat < 16 := gprNumber_lt16 _ _
    have hag := holds.agrees
    simp only [LoadOp.effect, cmpR64Imm8Effect, Effect.components, List.map, List.nil_append, List.cons_append] at hag
    have hzf : zfHolds u (match st.regs.get dst.toNat with | .const64 v => some (v == imm.signExtend 64) | _ => none) := by
      cases hg : st.regs.get dst.toNat with
      | unk => exact zfHolds_none u
      | bytes8 _ _ _ _ _ _ _ _ => exact zfHolds_none u
      | const64 v =>
        apply zfHolds_some
        have hv := hst.1 ⟨dst.toNat, hdstLt⟩; rw [hg] at hv
        change s.GPR[dst.toNat]'(by omega) = v at hv
        have hf := holds.flags
        have hread : (Operand.reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm modrm)) : Operand 64).read s = s.GPR[dst.toNat]'(by omega) :=
          gpr_val_eq_fin s dst hdstLt
        simp only [LoadOp.effect, cmpR64Imm8Effect, attempt_reg_eq, hread,
          Effect.FlagsHold, StatusFlagsOutcome.Allows, StatusFlagsOutcome.ofStatusFlags, FlagAllows, cmpSpec_zf] at hf
        have hzf0 := hf.2.2.2.1; rw [hv] at hzf0; exact hzf0
    refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_,
      ⟨hst.1.pres_of_effect hag (fun j hm => by simp at hm),
       fun p hp => (hst.2.1 p hp).of_gateByte_eq (hgbEq p.1), hzf⟩,
      fun addr _ => hgbEq addr⟩
    simpa [LoadOp.effect, cmpR64Imm8Effect, LoadOp.bytes, immBytes, ← bv64_add_ofNat] using holds.rip
  | cmpRaxImm32 rex imm =>
    simp only [SymState.step, Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    obtain ⟨hes, hnsm, ktab, holds, extEq⟩ := LoadOp.step m active (BitVec.ofNat 64 pc) (.cmpRaxImm32 rex imm) ok' atPC trivial run
    have hgbEq := noMem_external_eq extEq (by simp [LoadOp.effect, cmpRaxImm32Effect, writeBytes])
    have hag := holds.agrees
    simp only [LoadOp.effect, cmpRaxImm32Effect, Effect.components, List.map, List.nil_append, List.cons_append] at hag
    have hzf : zfHolds u (match st.regs.get 0 with | .const64 v => some (v == imm.signExtend 64) | _ => none) := by
      cases hg : st.regs.get 0 with
      | unk => exact zfHolds_none u
      | bytes8 _ _ _ _ _ _ _ _ => exact zfHolds_none u
      | const64 v =>
        apply zfHolds_some
        have hv := hst.1 ⟨0, by decide⟩; rw [hg] at hv
        change s.GPR[0]'(by omega) = v at hv
        have hf := holds.flags
        simp only [LoadOp.effect, cmpRaxImm32Effect, attempt_reg_eq, gpr_val_eq_fin s 0 (by decide),
          show (0 : BitVec 5).toNat = 0 from rfl,
          Effect.FlagsHold, StatusFlagsOutcome.Allows, StatusFlagsOutcome.ofStatusFlags, FlagAllows, cmpSpec_zf] at hf
        have hzf0 := hf.2.2.2.1; rw [hv] at hzf0; exact hzf0
    refine ⟨hes, selected_of_tables_sym active ktab, hnsm, ?_,
      ⟨hst.1.pres_of_effect hag (fun j hm => by simp at hm),
       fun p hp => (hst.2.1 p hp).of_gateByte_eq (hgbEq p.1), hzf⟩,
      fun addr _ => hgbEq addr⟩
    simpa [LoadOp.effect, cmpRaxImm32Effect, LoadOp.bytes, immBytes, ← bv64_add_ofNat] using holds.rip

/-! ### Subsumption (`SymState.subsumes`) & `SymBlock` execution engine -/

def SymByte.subsumes (want have_ : SymByte) : Bool :=
  match want with
  | .unk => true
  | _ => want == have_

theorem SymByte.subsumes_byte {env : LoadEnv} {actual : UInt8} {want have_ : SymByte}
    (hsub : want.subsumes have_ = true) (h : have_.ByteHolds env actual) :
    want.ByteHolds env actual := by
  cases want with
  | unk => trivial
  | lit b =>
    simp only [SymByte.subsumes, beq_iff_eq] at hsub; subst hsub; exact h
  | buf id idx =>
    simp only [SymByte.subsumes, beq_iff_eq] at hsub; subst hsub; exact h

theorem SymByte.subsumes_mem {env : LoadEnv} {s : KernelState} {a : Nat} {want have_ : SymByte}
    (hsub : want.subsumes have_ = true) (h : have_.MemHolds env s a) :
    want.MemHolds env s a := by
  cases want with
  | unk => trivial
  | lit b =>
    simp only [SymByte.subsumes, beq_iff_eq] at hsub; subst hsub; exact h
  | buf id idx =>
    simp only [SymByte.subsumes, beq_iff_eq] at hsub; subst hsub; exact h

def SymReg.subsumes (want have_ : SymReg) : Bool :=
  match want with
  | .unk => true
  | .const64 v =>
    match have_ with
    | .const64 v' => v == v'
    | _ => false
  | .bytes8 b0 b1 b2 b3 b4 b5 b6 b7 =>
    b0.subsumes (have_.byte 0) && b1.subsumes (have_.byte 1) &&
    b2.subsumes (have_.byte 2) && b3.subsumes (have_.byte 3) &&
    b4.subsumes (have_.byte 4) && b5.subsumes (have_.byte 5) &&
    b6.subsumes (have_.byte 6) && b7.subsumes (have_.byte 7)

theorem SymReg.subsumes_sound {env : LoadEnv} {actual : BitVec 64} {want have_ : SymReg}
    (hsub : want.subsumes have_ = true) (h : have_.Holds env actual) :
    want.Holds env actual := by
  cases want with
  | unk => trivial
  | const64 v =>
    cases have_ with
    | const64 v' =>
      simp only [SymReg.subsumes, beq_iff_eq] at hsub; subst hsub; exact h
    | _ => simp [SymReg.subsumes] at hsub
  | bytes8 b0 b1 b2 b3 b4 b5 b6 b7 =>
    simp only [SymReg.subsumes, Bool.and_eq_true] at hsub
    obtain ⟨⟨⟨⟨⟨⟨⟨s0, s1⟩, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, s7⟩ := hsub
    exact ⟨SymByte.subsumes_byte s0 (h.byte 0 (by decide)), SymByte.subsumes_byte s1 (h.byte 1 (by decide)),
           SymByte.subsumes_byte s2 (h.byte 2 (by decide)), SymByte.subsumes_byte s3 (h.byte 3 (by decide)),
           SymByte.subsumes_byte s4 (h.byte 4 (by decide)), SymByte.subsumes_byte s5 (h.byte 5 (by decide)),
           SymByte.subsumes_byte s6 (h.byte 6 (by decide)), SymByte.subsumes_byte s7 (h.byte 7 (by decide))⟩

def SymState.subsumes (want have_ : SymState) : Bool :=
  (List.range 16).all (fun k => (want.regs.get k).subsumes (have_.regs.get k)) &&
  want.mem.all (fun p => p.2.subsumes (have_.mem.get p.1)) &&
  (match want.zf with | none => true | some b => have_.zf == some b)

theorem SymState.subsumes_sound {env : LoadEnv} {s : KernelState} {want have_ : SymState}
    (hsub : want.subsumes have_ = true) (h : have_.Holds env s) :
    want.Holds env s := by
  simp only [SymState.subsumes, Bool.and_eq_true, List.all_eq_true] at hsub
  obtain ⟨⟨hregs, hmem⟩, hzf⟩ := hsub
  refine ⟨?_, ?_, ?_⟩
  · intro r
    exact SymReg.subsumes_sound (hregs r.val (List.mem_range.mpr r.isLt)) (h.1 r)
  · intro p hp
    exact SymByte.subsumes_mem (hmem p hp) (h.2.1.get p.1)
  · intro b hb
    rw [hb] at hzf
    exact h.2.2 b (beq_iff_eq.mp hzf)

/-! ### `SymBlock` — straight-line verified slice of `loadTable` -/

def inBoundsList (bounds : List (Nat × Nat)) (lo w : Nat) : Bool :=
  bounds.any (fun b => decide (b.1 ≤ lo) && decide (lo + w ≤ b.2))

def outsideBounds (bounds : List (Nat × Nat)) (addr : Nat) : Prop :=
  ∀ b ∈ bounds, addr < b.1 ∨ b.2 ≤ addr

theorem outsideBounds_of_inBoundsList {bounds lo w addr}
    (hin : inBoundsList bounds lo w = true) (hout : outsideBounds bounds addr) :
    addr < lo ∨ lo + w ≤ addr := by
  simp only [inBoundsList, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hin
  obtain ⟨b, hb, h1, h2⟩ := hin
  rcases hout b hb with hlt | hge <;> omega

/-! ### `gateKeepsFrames` for any checked `LoadOp` (zero kernel image evaluation!) -/

private def textSegSym : Loader.LoadSegment := ⟨5, 0x23000, 0x400000, 0x698f, 0x698f, 4096⟩

private theorem textSegSym_mem : textSegSym ∈ Qemu.image.loads :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

private theorem gateText_memByte {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    {off : Nat} (hi : off < 0x698f) :
    memByte s.external (BitVec.ofNat 64 (0x400000 + off)) = Qemu.image.byte (0x23000 + off) := by
  obtain ⟨ref, _, sid⟩ := m.user active
  have ht : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  obtain ⟨sp, _, _, vm, _, _, _, _, read⟩ := m.images.segment textSegSym_mem (show off < textSegSym.memsz from hi)
  have hsp : s.external.space? ref.task.space = some sp := by rw [sid]; exact vm
  have hcur : LinuxUserProofs.Memory.space s.external = sp := by
    simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?, active.1, ht, hsp]
  have hnat : (BitVec.ofNat 64 (0x400000 + off)).toNat = 0x400000 + off := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hread : sp.readByte? s.external.backing .read (0x400000 + off) = some (Qemu.image.byte (0x23000 + off)) :=
    read (by decide) hi
  rw [memByte_kernel _ _ (by rw [hnat]; unfold LinuxUserProofs.Memory.userLimit; omega), hcur, hnat]
  unfold AddressSpace.readByte? at hread
  unfold LinuxUserProofs.Memory.byte LinuxUserProofs.Memory.location
  cases hres : sp.resolve (0x400000 + off) with
  | none => simp [hres] at hread
  | some loc =>
    rcases loc with ⟨mp, pg, o⟩
    simp only [hres, bind, Option.bind, Option.map_some] at hread ⊢
    cases hallow : mp.permissions.allows .read <;> simp [hallow] at hread
    exact hread

private theorem loadOp_first_bytes (op : LoadOp) (hv : op.validB = true) :
    ∃ b0 b1 rest, op.bytes = b0 :: b1 :: rest ∧
      b0 ≠ 0xc3 ∧ b0 ≠ 0xe8 ∧ b0 ≠ 0xff ∧ (b0 = 0x41 → b1 ≠ 0xff) := by
  cases op with
  | movM8Imm8 am imm => exact ⟨0xC6, am.modrm 0, _, rfl, by decide, by decide, by decide, fun h => by cases h⟩
  | movM16Imm16 am imm => exact ⟨0x66, 0xC7, _, rfl, by decide, by decide, by decide, fun h => by cases h⟩
  | movM32Imm32 am imm => exact ⟨0xC7, am.modrm 0, _, rfl, by decide, by decide, by decide, fun h => by cases h⟩
  | movM64Imm32 rex am imm =>
    refine ⟨rex, 0xC7, _, rfl, ?_, ?_, ?_, fun _ => by decide⟩ <;> (intro h; subst h; simp [LoadOp.validB, isRexWB] at hv)
  | movM8R8 reg am => exact ⟨0x88, am.modrm reg, _, rfl, by decide, by decide, by decide, fun h => by cases h⟩
  | movM8R8Rex rex reg am =>
    refine ⟨rex, 0x88, _, rfl, ?_, ?_, ?_, fun _ => by decide⟩ <;> (intro h; subst h; simp [LoadOp.validB, isRexB] at hv)
  | movM32R32 reg am => exact ⟨0x89, am.modrm reg, _, rfl, by decide, by decide, by decide, fun h => by cases h⟩
  | movM64R64 rex reg am =>
    refine ⟨rex, 0x89, _, rfl, ?_, ?_, ?_, fun _ => by decide⟩ <;> (intro h; subst h; simp [LoadOp.validB, isRexWB] at hv)
  | movR64M64 rex reg am =>
    refine ⟨rex, 0x8B, _, rfl, ?_, ?_, ?_, fun _ => by decide⟩ <;> (intro h; subst h; simp [LoadOp.validB, isRexWB] at hv)
  | movR32M32 reg am => exact ⟨0x8B, am.modrm reg, _, rfl, by decide, by decide, by decide, fun h => by cases h⟩
  | movzxR32M8 reg am => exact ⟨0x0F, 0xB6, _, rfl, by decide, by decide, by decide, fun h => by cases h⟩
  | movzxR32M8Rex rex reg am =>
    refine ⟨rex, 0x0F, _, rfl, ?_, ?_, ?_, fun _ => by decide⟩ <;> (intro h; subst h; simp [LoadOp.validB, isRexNoWB] at hv)
  | leaR64 rex reg am =>
    refine ⟨rex, 0x8D, _, rfl, ?_, ?_, ?_, fun _ => by decide⟩ <;> (intro h; subst h; simp [LoadOp.validB, isRexWB] at hv)
  | movR64Imm32 rex modrm imm =>
    refine ⟨rex, 0xC7, _, rfl, ?_, ?_, ?_, fun _ => by decide⟩ <;> (intro h; subst h; simp [LoadOp.validB, isRexWB] at hv)
  | movR32Imm32 op imm =>
    cases h : immBytes 32 imm with
    | nil => simp [immBytes] at h
    | cons b1 rest =>
      refine ⟨op, b1, rest, by simp [LoadOp.bytes, h], ?_, ?_, ?_, fun h41 => by subst h41; simp [LoadOp.validB, isMovImmOpB] at hv⟩ <;>
        (intro h'; subst h'; simp [LoadOp.validB, isMovImmOpB] at hv)
  | movR32Imm32Rex rex op imm =>
    refine ⟨rex, op, _, rfl, ?_, ?_, ?_, fun _ hff => by subst hff; simp [LoadOp.validB, isMovImmOpB] at hv⟩ <;>
      (intro h; subst h; simp [LoadOp.validB, isRexNoWB] at hv)
  | movR8Imm8 op imm =>
    cases h : immBytes 8 imm with
    | nil => simp [immBytes] at h
    | cons b1 rest =>
      refine ⟨op, b1, rest, by simp [LoadOp.bytes, h], ?_, ?_, ?_, fun h41 => by subst h41; simp [LoadOp.validB, isMovR8LowB] at hv⟩ <;>
        (intro h'; subst h'; simp [LoadOp.validB, isMovR8LowB] at hv)
  | movR8Imm8Rex rex op imm =>
    refine ⟨rex, op, _, rfl, ?_, ?_, ?_, fun _ hff => by subst hff; simp [LoadOp.validB, isMovR8OpB] at hv⟩ <;>
      (intro h; subst h; simp [LoadOp.validB, isRexB] at hv)
  | movR64R64 rex modrm =>
    refine ⟨rex, 0x89, _, rfl, ?_, ?_, ?_, fun _ => by decide⟩ <;> (intro h; subst h; simp [LoadOp.validB, isRexWB] at hv)
  | movR32R32Rex rex modrm =>
    refine ⟨rex, 0x89, _, rfl, ?_, ?_, ?_, fun _ => by decide⟩ <;> (intro h; subst h; simp [LoadOp.validB, isRexNoWB] at hv)
  | xorR32R32 modrm => exact ⟨0x31, modrm, _, rfl, by decide, by decide, by decide, fun h => by cases h⟩
  | xorR32R32Rex rex modrm =>
    refine ⟨rex, 0x31, _, rfl, ?_, ?_, ?_, fun _ => by decide⟩ <;> (intro h; subst h; simp [LoadOp.validB, isRexNoWB] at hv)
  | testR32R32 modrm => exact ⟨0x85, modrm, _, rfl, by decide, by decide, by decide, fun h => by cases h⟩
  | testR64R64 rex modrm =>
    refine ⟨rex, 0x85, _, rfl, ?_, ?_, ?_, fun _ => by decide⟩ <;> (intro h; subst h; simp [LoadOp.validB, isRexWB] at hv)
  | testR8R8 modrm => exact ⟨0x84, modrm, _, rfl, by decide, by decide, by decide, fun h => by cases h⟩
  | testR8R8Rex rex modrm =>
    refine ⟨rex, 0x84, _, rfl, ?_, ?_, ?_, fun _ => by decide⟩ <;> (intro h; subst h; simp [LoadOp.validB, isRexB] at hv)
  | setccR8 cc modrm => exact ⟨0x0F, setccOpcode cc, _, rfl, by decide, by decide, by decide, fun h => by cases h⟩
  | setccR8Rex cc rex modrm =>
    refine ⟨rex, 0x0F, _, rfl, ?_, ?_, ?_, fun _ => by decide⟩ <;> (intro h; subst h; simp [LoadOp.validB, isRexB] at hv)
  | orR8R8 modrm => exact ⟨0x08, modrm, _, rfl, by decide, by decide, by decide, fun h => by cases h⟩
  | orR8R8Rex rex modrm =>
    refine ⟨rex, 0x08, _, rfl, ?_, ?_, ?_, fun _ => by decide⟩ <;> (intro h; subst h; simp [LoadOp.validB, isRexB] at hv)
  | cmpM8Imm8 am imm => exact ⟨0x80, am.modrm 7, _, rfl, by decide, by decide, by decide, fun h => by cases h⟩
  | cmpM64Imm8 rex am imm =>
    refine ⟨rex, 0x83, _, rfl, ?_, ?_, ?_, fun _ => by decide⟩ <;> (intro h; subst h; simp [LoadOp.validB, isRexWB] at hv)
  | cmpAlImm8 imm =>
    cases h : immBytes 8 imm with
    | nil => simp [immBytes] at h
    | cons b1 rest => exact ⟨0x3C, b1, rest, by simp [LoadOp.bytes, h], by decide, by decide, by decide, fun h => by cases h⟩
  | cmpR8Imm8Rex rex modrm imm =>
    refine ⟨rex, 0x80, _, rfl, ?_, ?_, ?_, fun _ => by decide⟩ <;> (intro h; subst h; simp [LoadOp.validB, isRexB] at hv)
  | cmpR64Imm8 rex modrm imm =>
    refine ⟨rex, 0x83, _, rfl, ?_, ?_, ?_, fun _ => by decide⟩ <;> (intro h; subst h; simp [LoadOp.validB, isRexWB] at hv)
  | cmpRaxImm32 rex imm =>
    refine ⟨rex, 0x3D, _, rfl, ?_, ?_, ?_, fun _ => by decide⟩ <;> (intro h; subst h; simp [LoadOp.validB, isRexWB] at hv)

private theorem textSection_size : Img.textSection.bytes.size = 0x698f := by decide

private theorem gateKeepsFrames_of_loadOp {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    {pc : Nat} {op : LoadOp} (ok : checkLoadInsn pc op = true)
    (atPC : s.RIP = BitVec.ofNat 64 pc) (hne : pc ≠ 0x400083) :
    gateKeepsFrames pc = true := by
  simp only [checkLoadInsn, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨hval, hlo⟩, hhi⟩, hchunk⟩, hfit⟩, _⟩, _⟩, hbytes⟩ := ok
  obtain ⟨b0, b1, rest, hcons, hb0c3, hb0e8, hb0ff, hb041⟩ := loadOp_first_bytes op hval
  have hpcLt : pc < 2 ^ 64 := by omega
  have hpcToNat : (BitVec.ofNat 64 pc).toNat = pc := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpcLt]
  have hlen : 2 ≤ op.bytes.length := by rw [hcons]; simp
  have hsz : Img.textSection.bytes.size = 0x698f := textSection_size
  have hgate := m.gateAt active (by rw [atPC, hpcToNat]; omega) (by rw [atPC, hpcToNat]; omega)
  obtain ⟨loc, hloc, _⟩ := hgate.framedLocation
  have hreached : ReleasePC.reached pc = true := by
    rw [atPC] at hloc
    cases hr : ReleasePC.reached pc with
    | true => rfl
    | false => simp [Control.locate, hpcToNat, hr, guard, bind, Option.bind, Alternative.failure] at hloc
  have hloaded : ∀ x ∈ codeRange (BitVec.ofNat 64 pc) op.bytes, x ∈ Img.code := by
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) (pc - 0x400000) op.bytes.length hbytes hchunk hfit
    apply BitVec.eq_of_toNat_eq
    have haddr : Img.textSection.address.toNat = 0x400000 := rfl
    rw [BitVec.toNat_add, haddr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : pc - 0x400000 < 2 ^ 64),
      Nat.add_sub_of_le hlo, Nat.mod_eq_of_lt hpcLt, hpcToNat]
  have hfetch := m.fetch active hloaded
  rw [hcons] at hfetch
  have hmb0 : memByte s.external (BitVec.ofNat 64 pc) = b0 := by
    obtain ⟨_, _, _, hEq⟩ := (hfetch _ List.mem_cons_self).2
    rw [memByte_kernel _ _ (by rw [hpcToNat]; unfold LinuxUserProofs.Memory.userLimit; omega)]
    exact hEq
  have hmb1 : memByte s.external (BitVec.ofNat 64 (pc + 1)) = b1 := by
    have h := (hfetch _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    have hadd : BitVec.ofNat 64 pc + 1 = BitVec.ofNat 64 (pc + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, Nat.mod_eq_of_lt hpcLt, Nat.mod_eq_of_lt (by omega : pc + 1 < 2 ^ 64)]
    rw [hadd] at h
    obtain ⟨_, _, _, hEq⟩ := h
    have hpc1ToNat : (BitVec.ofNat 64 (pc + 1)).toNat = pc + 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [memByte_kernel _ _ (by rw [hpc1ToNat]; unfold LinuxUserProofs.Memory.userLimit; omega)]
    exact hEq
  have hq0 : Qemu.image.byte (0x23000 + (pc - 0x400000) + 0) = b0 := by
    have ht0 := gateText_memByte m active (off := pc - 0x400000) (by omega)
    rw [Nat.add_sub_of_le hlo] at ht0
    rw [Nat.add_zero, ← ht0, hmb0]
  have hq1 : Qemu.image.byte (0x23000 + (pc - 0x400000) + 1) = b1 := by
    have ht1 := gateText_memByte m active (off := pc - 0x400000 + 1) (by omega)
    rw [show 0x400000 + (pc - 0x400000 + 1) = pc + 1 by omega,
        show 0x23000 + (pc - 0x400000 + 1) = 0x23000 + (pc - 0x400000) + 1 by omega] at ht1
    rw [← ht1, hmb1]
  have hnotCall : (gateCallLength pc).isNone = true := by
    unfold gateCallLength
    simp only [hreached, guard, ↓reduceIte, bind, Option.bind, pure]
    change (if Qemu.image.byte (0x23000 + (pc - 0x400000) + 0) == 0xe8 then some 5
      else if Qemu.image.byte (0x23000 + (pc - 0x400000) + 0) == 0xff &&
              Qemu.image.byte (0x23000 + (pc - 0x400000) + 1) == 0x15 then some 6
      else if Qemu.image.byte (0x23000 + (pc - 0x400000) + 0) == 0x41 &&
              Qemu.image.byte (0x23000 + (pc - 0x400000) + 1) == 0xff &&
              Qemu.image.byte (0x23000 + (pc - 0x400000) + 2) == 0xd4 then some 3
      else none).isNone = true
    rw [hq0, hq1]
    have he8 : (b0 == 0xe8) = false := beq_false_of_ne hb0e8
    have hff : (b0 == 0xff) = false := beq_false_of_ne hb0ff
    simp only [he8, hff, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    by_cases h41 : b0 = 0x41
    · have hb1ne : (b1 == 0xff) = false := beq_false_of_ne (hb041 h41)
      simp [h41, hb1ne]
    · have hb0ne : (b0 == 0x41) = false := beq_false_of_ne h41
      simp [hb0ne]
  simp only [gateKeepsFrames, Bool.and_eq_true, bne_iff_ne]
  refine ⟨⟨⟨hreached, hne⟩, hnotCall⟩, ?_⟩
  change Qemu.image.byte (0x23000 + (pc - 0x400000) + 0) ≠ 0xc3
  rw [hq0]
  exact hb0c3

/-- Run `SymState.step` sequentially over `insns`, checking contiguous PCs (`pc ≠ 0x400083`)
and that every memory write stays inside `writeBounds`. Returns `some (endPC, finalSt)` on success. -/
def runSymSlice (trackMem : Bool) (writeBounds : List (Nat × Nat)) :
    Nat → List (Nat × LoadOp) → SymState → Option (Nat × SymState)
  | curPC, [], st => some (curPC, st)
  | curPC, (pc, op) :: rest, st =>
    if pc == curPC && pc != 0x400083 then
      match st.step pc op trackMem with
      | none => none
      | some (st', wr) =>
        let okWr := match wr with
          | none => true
          | some (lo, w) => inBoundsList writeBounds lo w
        if okWr then
          runSymSlice trackMem writeBounds (pc + op.bytes.length) rest st'
        else none
    else none

structure SymBlock where
  startPC     : Nat
  endPC       : Nat
  tblIdx      : Nat
  tblLen      : Nat
  trackMem    : Bool := true
  writeBounds : List (Nat × Nat)
  initSt      : SymState
  endSt       : SymState

def SymBlock.insns (blk : SymBlock) : List (Nat × LoadOp) :=
  (loadTable.drop blk.tblIdx).take blk.tblLen

theorem SymBlock.insns_mem {blk : SymBlock} {r} (hr : r ∈ blk.insns) : r ∈ loadTable :=
  List.mem_of_mem_drop (List.mem_of_mem_take hr)

def SymBlock.check (blk : SymBlock) : Bool :=
  match runSymSlice blk.trackMem blk.writeBounds blk.startPC blk.insns blk.initSt with
  | none => false
  | some (ep, finalSt) => ep == blk.endPC && blk.endSt.subsumes finalSt

theorem SymBlock.insns_ne_of_check {blk : SymBlock}
    (hchk : blk.check = true) (hne : blk.startPC ≠ blk.endPC) : blk.insns ≠ [] := by
  intro heq
  unfold SymBlock.check at hchk
  rw [heq] at hchk
  simp only [runSymSlice, Bool.and_eq_true, beq_iff_eq] at hchk
  exact hne hchk.1

/-- Intermediate state of a running `SymBlock` at instruction index `idx` (`0 ≤ idx < blk.insns.length`). -/
def SymBlock.At (blk : SymBlock) (env : LoadEnv) (s : KernelState) (idx : Nat) : Prop :=
  ∃ pc st, idx < blk.insns.length ∧
    runSymSlice blk.trackMem blk.writeBounds blk.startPC (blk.insns.take idx) blk.initSt = some (pc, st) ∧
    s.RIP = BitVec.ofNat 64 pc ∧ st.Holds env s

private theorem runSymSlice_append {trackMem wb pc xs ys st pc1 st1}
    (h : runSymSlice trackMem wb pc (xs ++ ys) st = some (pc1, st1)) :
    ∃ pc0 st0, runSymSlice trackMem wb pc xs st = some (pc0, st0) ∧
      runSymSlice trackMem wb pc0 ys st0 = some (pc1, st1) := by
  induction xs generalizing pc st with
  | nil => exact ⟨pc, st, rfl, h⟩
  | cons hd tl ih =>
    rcases hd with ⟨p, op⟩
    simp only [List.cons_append, runSymSlice] at h ⊢
    cases hcond : (p == pc && p != 0x400083) with
    | false => rw [hcond] at h; simp at h
    | true =>
      rw [hcond] at h; simp only [↓reduceIte] at h ⊢
      cases hs : st.step p op trackMem with
      | none => rw [hs] at h; cases h
      | some res =>
        rw [hs] at h; rcases res with ⟨st', wr⟩
        dsimp only at h ⊢
        cases hok : (match wr with | none => true | some (lo, w) => inBoundsList wb lo w) with
        | false => rw [hok] at h; simp at h
        | true => rw [hok] at h; simp only [↓reduceIte] at h ⊢; exact ih h

private theorem runSymSlice_det {trackMem wb pc xs st a b}
    (h1 : runSymSlice trackMem wb pc xs st = some a)
    (h2 : runSymSlice trackMem wb pc xs st = some b) : a = b :=
  Option.some.inj (h1.symm.trans h2)

theorem SymBlock.enter {blk : SymBlock} {env : LoadEnv} {s : KernelState}
    (_hchk : blk.check = true) (hne : blk.insns ≠ [])
    (atPC : s.RIP = BitVec.ofNat 64 blk.startPC) (hinit : blk.initSt.Holds env s) :
    blk.At env s 0 :=
  ⟨blk.startPC, blk.initSt, List.length_pos_iff.mpr hne, rfl, atPC, hinit⟩

/-- One step inside a checked `SymBlock`: either advances `idx → idx + 1` or exits at `blk.endPC`
with `blk.endSt.Holds env u`, always preserving `es = []`, `Control.selected`, `nsmRequests`,
`callStack`, and every `Control.gateByte` outside `blk.writeBounds`! -/
theorem SymBlock.step {blk : SymBlock} {env : LoadEnv} {h : List Edge} {s : KernelState} {i : StepInputs} {u : KernelState} {es : List Event} {idx : Nat}
    (hchk : blk.check = true)
    (m : Control.MachineControl h s) (active : Control.selected s)
    (hat : blk.At env s idx)
    (run : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ Control.selected u ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
    callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h ∧
    (∀ addr, outsideBounds blk.writeBounds addr → Control.gateByte u addr = Control.gateByte s addr) ∧
    (blk.At env u (idx + 1) ∨ (u.RIP = BitVec.ofNat 64 blk.endPC ∧ blk.endSt.Holds env u)) := by
  obtain ⟨pc, st, hlt, hpre, atPC, hst⟩ := hat
  unfold SymBlock.check at hchk
  cases hfull : runSymSlice blk.trackMem blk.writeBounds blk.startPC blk.insns blk.initSt with
  | none => rw [hfull] at hchk; cases hchk
  | some fin =>
    rcases fin with ⟨ep, finalSt⟩
    rw [hfull] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨rfl, hsub⟩ := hchk
    have hsplit : blk.insns = blk.insns.take idx ++ blk.insns[idx]'hlt :: blk.insns.drop (idx + 1) := by
      have h1 := (List.take_append_drop idx blk.insns).symm
      rw [List.drop_eq_getElem_cons hlt] at h1
      exact h1
    rw [hsplit] at hfull
    obtain ⟨pc0, st0, hpre0, htail⟩ := runSymSlice_append hfull
    have hpair := runSymSlice_det hpre hpre0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    rcases helem : blk.insns[idx]'hlt with ⟨ip, op⟩
    rw [helem] at htail
    simp only [runSymSlice] at htail
    cases hcond : (ip == pc && ip != 0x400083) with
    | false => rw [hcond] at htail; simp at htail
    | true =>
      rw [hcond] at htail; simp only [↓reduceIte] at htail
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
      obtain ⟨hip, hne⟩ := hcond
      subst ip
      cases hstStep : st.step pc op blk.trackMem with
      | none => rw [hstStep] at htail; cases htail
      | some res =>
        rw [hstStep] at htail
        rcases res with ⟨st', wr⟩
        dsimp only at htail
        cases hokWr : (match wr with | none => true | some (lo, w) => inBoundsList blk.writeBounds lo w) with
        | false => rw [hokWr] at htail; simp at htail
        | true =>
          rw [hokWr] at htail; simp only [↓reduceIte] at htail
          have hmem : (pc, op) ∈ loadTable := SymBlock.insns_mem (helem ▸ List.getElem_mem hlt)
          have hok : checkLoadInsn pc op = true := loadTable_ok (pc, op) hmem
          obtain ⟨hes, hselU, hnsm, hripU, hst'U, hgbU⟩ :=
            SymState.step_sound m active hok atPC hst hstStep run
          have hpcLt : pc < 2 ^ 64 := by
            simp only [checkLoadInsn, Bool.and_eq_true, decide_eq_true_eq] at hok; omega
          have hpcToNat : (BitVec.ofNat 64 pc).toNat = pc := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpcLt]
          have hkeep : gateKeepsFrames pc = true := gateKeepsFrames_of_loadOp m active hok atPC hne
          have hcs : callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h := by
            rw [callStack_snoc, stackChange_of_keepPC (e := ⟨s, .run i, u, es⟩) (by simpa [atPC, hpcToNat] using hkeep)]; rfl
          have hout : ∀ addr, outsideBounds blk.writeBounds addr → Control.gateByte u addr = Control.gateByte s addr := by
            intro addr hwb
            apply hgbU addr
            cases wr with
            | none => trivial
            | some rwPair => exact outsideBounds_of_inBoundsList hokWr hwb
          refine ⟨hes, hselU, hnsm, hcs, hout, ?_⟩
          by_cases hmore : idx + 1 < blk.insns.length
          · left
            refine ⟨pc + op.bytes.length, st', hmore, ?_, hripU, hst'U⟩
            have htake : blk.insns.take (idx + 1) = blk.insns.take idx ++ [(pc, op)] := by
              rw [List.take_succ_eq_append_getElem hlt, helem]
            rw [htake]
            have hrunAppend : ∀ (xs ys : List (Nat × LoadOp)) (p0 p1 : Nat) (s0 s1 : SymState),
                runSymSlice blk.trackMem blk.writeBounds p0 xs s0 = some (p1, s1) →
                runSymSlice blk.trackMem blk.writeBounds p0 (xs ++ ys) s0 =
                  runSymSlice blk.trackMem blk.writeBounds p1 ys s1 := by
              intro xs
              induction xs with
              | nil =>
                intro ys p0 p1 s0 s1 h1
                simp only [runSymSlice, Option.some.injEq, Prod.mk.injEq] at h1
                obtain ⟨rfl, rfl⟩ := h1; rfl
              | cons hd tl ih =>
                intro ys p0 p1 s0 s1 h1
                rcases hd with ⟨pa, opa⟩
                simp only [List.cons_append, runSymSlice] at h1 ⊢
                cases hc2 : (pa == p0 && pa != 0x400083) with
                | false => rw [hc2] at h1; simp at h1
                | true =>
                  rw [hc2] at h1; simp only [↓reduceIte] at h1 ⊢
                  cases hs2 : s0.step pa opa blk.trackMem with
                  | none => rw [hs2] at h1; cases h1
                  | some r2 =>
                    rw [hs2] at h1; rcases r2 with ⟨s2, w2⟩
                    dsimp only at h1 ⊢
                    cases hw2 : (match w2 with | none => true | some (lo, w) => inBoundsList blk.writeBounds lo w) with
                    | false => rw [hw2] at h1; simp at h1
                    | true => rw [hw2] at h1; simp only [↓reduceIte] at h1 ⊢; exact ih ys _ p1 s2 s1 h1
            rw [hrunAppend _ _ _ _ _ _ hpre]
            have hneB : (pc != 0x400083) = true := bne_iff_ne.mpr hne
            simp only [runSymSlice, beq_self_eq_true, hneB, Bool.and_self,
              ↓reduceIte, hstStep, hokWr]
          · right
            have hdrop : blk.insns.drop (idx + 1) = [] := List.drop_eq_nil_of_le (by omega)
            rw [hdrop] at htail
            simp only [runSymSlice, Option.some.injEq, Prod.mk.injEq] at htail
            obtain ⟨hep, rfl⟩ := htail
            rw [hep] at hripU
            exact ⟨hripU, SymState.subsumes_sound hsub hst'U⟩

/-! ### Bridge lemmas between `SymMem` / `Control.gateByte` and `bytesAt` / `wordAt` / `slicesAt` / `RustSlicesAt` -/

theorem bytesAt_empty {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    (addr : Nat) : bytesAt s addr ByteArray.empty := by
  obtain ⟨ref, _, sid⟩ := m.user active
  have ht : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  obtain ⟨_, _, _, sp, _, vm, _⟩ := m.images.source
  have hsp : s.external.space? ref.task.space = some sp := by rw [sid]; exact vm
  exact bytesAt_of_observed_bytes ht hsp (fun i => Fin.elim0 i)

theorem bytesAt_of_gateBytes {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    {addr : Nat} {bs : ByteArray}
    (hall : ∀ i : Fin bs.size, Control.gateByte s (addr + i.val) = some (bs.data[i.val]'i.isLt)) :
    bytesAt s addr bs := by
  obtain ⟨ref, _, sid⟩ := m.user active
  have ht : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  obtain ⟨_, _, _, sp, _, vm, _⟩ := m.images.source
  have hsp : s.external.space? ref.task.space = some sp := by rw [sid]; exact vm
  exact bytesAt_of_observed_bytes ht hsp (fun i => by
    have hlt : i.val < bs.size := by rw [show bs.size = bs.data.toList.length from Array.length_toList.symm]; exact i.isLt
    have hget : bs.data.toList[i] = bs.data[i.val]'hlt := Array.getElem_toList hlt
    rw [hget]
    exact hall ⟨i.val, hlt⟩)

theorem gateByte_of_bytesAt {s addr bs} (hb : bytesAt s addr bs) (i : Nat) (hi : i < bs.size) :
    Control.gateByte s (addr + i) = some (bs.data[i]'hi) := by
  cases pid : s.external.task? pid1 with
  | none => simp [bytesAt, memory, pid] at hb
  | some t =>
    cases vm : s.external.space? t.space with
    | none => simp [bytesAt, memory, pid, vm] at hb
    | some sp =>
      have h := observed_bytes_of_bytesAt pid vm hb ⟨i, by rw [Array.length_toList]; exact hi⟩
      simpa [Array.getElem_toList] using h

theorem symMem_range_of_bytesAt {env : LoadEnv} {s : KernelState} {addr : Nat} {id : BufId} {off len : Nat}
    (hb : bytesAt s addr ((env.buf id).extract off (off + len)))
    (hfit : off + len ≤ (env.buf id).size) :
    ∀ k < len, SymByte.MemHolds env s (addr + k) (.buf id (off + k)) := by
  intro k hk
  have hsz : ((env.buf id).extract off (off + len)).size = len := by
    simp only [ByteArray.size_extract]; omega
  have hgb := gateByte_of_bytesAt hb k (by omega)
  have hdata : (env.buf id).data.size = (env.buf id).size := rfl
  have hdata2 : ((env.buf id).extract off (off + len)).data.size = ((env.buf id).extract off (off + len)).size := rfl
  have hidx : off + k < (env.buf id).data.size := by omega
  have hget : ((env.buf id).extract off (off + len)).data[k]'(by omega) = (env.buf id).data[off + k]'hidx := by
    simp [ByteArray.extract, ByteArray.copySlice, Array.getElem_extract]
  rw [hget] at hgb
  exact ⟨(env.buf id).data[off + k]'hidx, Array.getElem?_eq_getElem hidx, hgb⟩

theorem symMem_buf_of_bytesAt {env : LoadEnv} {s : KernelState} {addr : Nat} {id : BufId} (hb : bytesAt s addr (env.buf id)) :
    ∀ k < (env.buf id).size, SymByte.MemHolds env s (addr + k) (.buf id k) := by
  intro k hk
  have hgb := gateByte_of_bytesAt hb k hk
  exact ⟨(env.buf id).data[k]'hk, Array.getElem?_eq_getElem hk, hgb⟩

private theorem byteArray_toList_eq_data_toList (b : ByteArray) : b.toList = b.data.toList := by
  have go : ∀ k i r, i + k = b.size → ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
    intro k
    induction k with
    | zero =>
      intro i r hik
      have hge : ¬ (i < b.size) := by omega
      unfold ByteArray.toList.loop
      simp only [hge, ↓reduceIte]
      have hdrop : b.data.toList.drop i = [] := List.drop_eq_nil_of_le (by rw [Array.length_toList]; exact Nat.le_of_not_lt hge)
      simp [hdrop]
    | succ k ih =>
      intro i r hik
      have hlt : i < b.size := by omega
      unfold ByteArray.toList.loop
      simp only [hlt, ↓reduceIte]
      rw [ih (i + 1) (b.get! i :: r) (by omega)]
      have hget : b.get! i = b.data.toList[i]'(by rw [Array.length_toList]; exact hlt) := by
        change b.data.getD i 0 = _
        simp [Array.getD, hlt, Array.getElem_toList]
      rw [List.reverse_cons, List.append_assoc, List.singleton_append, hget, ← List.drop_eq_getElem_cons]
  have h := go b.size 0 [] (by omega)
  simpa [ByteArray.toList] using h

private theorem littleBytes8_list (n : Nat) :
    (littleBytes 8 n).data.toList =
      [UInt8.ofNat (n / 256 ^ 0 % 256), UInt8.ofNat (n / 256 ^ 1 % 256),
       UInt8.ofNat (n / 256 ^ 2 % 256), UInt8.ofNat (n / 256 ^ 3 % 256),
       UInt8.ofNat (n / 256 ^ 4 % 256), UInt8.ofNat (n / 256 ^ 5 % 256),
       UInt8.ofNat (n / 256 ^ 6 % 256), UInt8.ofNat (n / 256 ^ 7 % 256)] := by
  have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  simp [littleBytes, octets, Hpke.be, Standards.SECG.ECC.Encoding.natToOctets,
    byteArray_toList_eq_data_toList, Array.toList_map, hr]

private theorem littleBytes8_size (n : Nat) : (littleBytes 8 n).size = 8 := by
  rw [show (littleBytes 8 n).size = (littleBytes 8 n).data.toList.length from Array.length_toList.symm,
    littleBytes8_list n]
  rfl

private theorem littleBytes8_get (n : Nat) (k : Nat) (hk : k < 8) (hlt : n < 2 ^ 64) :
    (littleBytes 8 n).data[k]'(by rw [show (littleBytes 8 n).data.size = (littleBytes 8 n).size from rfl, littleBytes8_size]; exact hk) =
      storedByte (BitVec.ofNat 64 n) k := by
  have hlt' : k < (littleBytes 8 n).data.toList.length := by rw [littleBytes8_list]; exact hk
  rw [← Array.getElem_toList hlt']
  have h8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [littleBytes8_list n, List.getElem_cons_zero, List.getElem_cons_succ, storedByte,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.shiftRight_eq_div_pow]
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (UInt8.ofNat _).toNat = (UInt8.ofNat _).toNat
    simp

theorem symMem_wordAt {env : LoadEnv} {s : KernelState} {addr n : Nat} (hlt : n < 2 ^ 64) (hw : wordAt s addr n) :
    ∀ k < 8, SymByte.MemHolds env s (addr + k) (.lit (storedByte (BitVec.ofNat 64 n) k)) := by
  intro k hk
  have hsz := littleBytes8_size n
  have hgb := gateByte_of_bytesAt hw k (by omega)
  have hbyte := littleBytes8_get n k hk hlt
  rwa [hbyte] at hgb

theorem wordAt_of_gateBytes {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    {addr n : Nat} (hlt : n < 2 ^ 64)
    (hall : ∀ k : Fin 8, Control.gateByte s (addr + k.val) = some (storedByte (BitVec.ofNat 64 n) k.val)) :
    wordAt s addr n := by
  apply bytesAt_of_gateBytes m active
  intro i
  have hi8 : i.val < 8 := Nat.lt_of_lt_of_eq i.isLt (littleBytes8_size n)
  rw [littleBytes8_get n i.val hi8 hlt]
  exact hall ⟨i.val, hi8⟩

theorem bytesAt_of_symBuf {h : List Edge} {s : KernelState} {env : LoadEnv} {id : BufId} {addr off len : Nat}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (hfit : off + len ≤ (env.buf id).size)
    (hall : ∀ k < len, SymByte.MemHolds env s (addr + k) (.buf id (off + k))) :
    bytesAt s addr ((env.buf id).extract off (off + len)) := by
  apply bytesAt_of_gateBytes m active
  intro i
  have hsz : ((env.buf id).extract off (off + len)).size = len := by
    simp only [ByteArray.size_extract]; omega
  have hdata : (env.buf id).data.size = (env.buf id).size := rfl
  have hi : i.val < len := by omega
  obtain ⟨b, hidx, hgb⟩ := hall i.val hi
  have hidx2 : off + i.val < (env.buf id).data.size := by omega
  have hget : ((env.buf id).extract off (off + len)).data[i.val]'i.isLt = (env.buf id).data[off + i.val]'hidx2 := by
    simp [ByteArray.extract, ByteArray.copySlice, Array.getElem_extract]
  rw [hget]
  have hget2 : (env.buf id).data[off + i.val]? = some ((env.buf id).data[off + i.val]'hidx2) :=
    Array.getElem?_eq_getElem hidx2
  have hbEq : b = (env.buf id).data[off + i.val]'hidx2 := Option.some.inj (hidx.symm.trans hget2)
  rwa [← hbEq]

theorem bytesAt_of_symBuf_full {h : List Edge} {s : KernelState} {env : LoadEnv} {id : BufId} {addr : Nat}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (hall : ∀ k < (env.buf id).size, SymByte.MemHolds env s (addr + k) (.buf id k)) :
    bytesAt s addr (env.buf id) := by
  apply bytesAt_of_gateBytes m active
  intro i
  obtain ⟨b, hidx, hgb⟩ := hall i.val i.isLt
  have hget2 : (env.buf id).data[i.val]? = some ((env.buf id).data[i.val]'i.isLt) :=
    Array.getElem?_eq_getElem i.isLt
  have hbEq : b = (env.buf id).data[i.val]'i.isLt := Option.some.inj (hidx.symm.trans hget2)
  rwa [← hbEq]

theorem bytesAt_append_of_gateBytes {s : KernelState} {addr : Nat} {a b : ByteArray}
    (ha : bytesAt s addr a) (hb : bytesAt s (addr + a.size) b) :
    bytesAt s addr (a ++ b) :=
  bytesAt_append ha hb

/-- Helpers for building compact `SymMem` specs in `LoadBlocks`. -/
def symRange (addr : Nat) (id : BufId) (off len : Nat) : SymMem :=
  (List.range len).map (fun k => (addr + k, .buf id (off + k)))

def symWord64 (addr : Nat) (v : BitVec 64) : SymMem :=
  (List.range 8).map (fun k => (addr + k, .lit (storedByte v k)))

def symBytesLit (addr : Nat) (bs : List UInt8) : SymMem :=
  (List.range bs.length).map (fun k => (addr + k, .lit (bs.getD k 0)))

theorem symRange_holds {env : LoadEnv} {s : KernelState} {addr : Nat} {id : BufId} {off len : Nat}
    (h : ∀ k < len, SymByte.MemHolds env s (addr + k) (.buf id (off + k))) :
    (symRange addr id off len).Holds env s := by
  intro p hp
  simp only [symRange, List.mem_map, List.mem_range] at hp
  obtain ⟨k, hk, rfl⟩ := hp
  exact h k hk

theorem symRange_elim {env : LoadEnv} {s : KernelState} {addr : Nat} {id : BufId} {off len : Nat}
    (h : (symRange addr id off len).Holds env s) :
    ∀ k < len, SymByte.MemHolds env s (addr + k) (.buf id (off + k)) := by
  intro k hk
  exact h (addr + k, .buf id (off + k)) (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)

theorem symWord64_holds {env : LoadEnv} {s : KernelState} {addr : Nat} {v : BitVec 64}
    (h : ∀ k < 8, Control.gateByte s (addr + k) = some (storedByte v k)) :
    (symWord64 addr v).Holds env s := by
  intro p hp
  simp only [symWord64, List.mem_map, List.mem_range] at hp
  obtain ⟨k, hk, rfl⟩ := hp
  exact h k hk

theorem symWord64_elim {env : LoadEnv} {s : KernelState} {addr : Nat} {v : BitVec 64}
    (h : (symWord64 addr v).Holds env s) :
    ∀ k : Fin 8, Control.gateByte s (addr + k.val) = some (storedByte v k.val) := by
  intro k
  exact h (addr + k.val, .lit (storedByte v k.val)) (List.mem_map.mpr ⟨k.val, List.mem_range.mpr k.isLt, rfl⟩)

theorem symMem_append_holds {env : LoadEnv} {s : KernelState} {m1 m2 : SymMem}
    (h1 : m1.Holds env s) (h2 : m2.Holds env s) : (m1 ++ m2).Holds env s := by
  intro p hp
  rcases List.mem_append.mp hp with hp1 | hp2
  · exact h1 p hp1
  · exact h2 p hp2

end ProvableZdr.Gate.Proof.Receive
