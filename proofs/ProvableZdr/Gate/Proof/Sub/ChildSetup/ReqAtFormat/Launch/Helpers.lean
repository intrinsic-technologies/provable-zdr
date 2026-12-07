import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
import ProvableZdr.Gate.Contracts.CallSetup.DispatcherSource
import ProvableZdr.Gate.Contracts.Receive.LoadBlock
import ProvableZdr.Gate.Contracts.Receive.LoadSlot
import ProvableZdr.Gate.Contracts.Receive.WeightsHeader
import ProvableZdr.Gate.Proof.WriteCensus.SpecialRows
import ProvableZdr.Gate.Proof.Sub.SealSite.Nonce
import ProvableZdr.Gate.Proof.Sub.Kept.Regs
import ProvableZdr.Gate.Proof.ReceiveChunks
import ProvableZdr.Gate.Proof.ReceiveWeightsWord

/-! # Machine helpers of the REQ/END argument prelude

Copy of the helpers in `Sub/Pid1OpenSites/Launch/Start{Base,Front,FrontB}.lean`
(themselves copies of private main-proof lemmas). Those files sit above the history induction only
through an import; the lemmas use the machine facts of one state. -/

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs CallSetup Census CryptoBridge
  WriteCensus

/-- The bytes of `b` at `addr`, as PID 1 reads them. -/
def Seen (s : KernelState) (addr : Nat) (b : ByteArray) : Prop :=
  ∀ i : Fin b.data.toList.length, Control.gateByte s (addr + i.val) = some b.data.toList[i]

/-- Copy of `Sub.SealSite.misses` (private). -/
theorem misses {base : BitVec 64} {lo width a : Nat} (place : base.toNat = lo)
    (fits : lo + width ≤ 2^64) (apart : a < lo ∨ lo + width ≤ a) :
    ¬ ∃ n < width, a = (base + BitVec.ofNat 64 n).toNat := by
  rintro ⟨n, hn, rfl⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := n) (by omega), place,
    Nat.mod_eq_of_lt (by omega)] at apart
  omega

/-- Copy of `Sub.SealSite.unwritten` (private). -/
theorem unwritten {pc : BitVec 64} (spec : WriteSpec pc .none) {h s w i u es}
    (inv : Invariant installed h s w) (on : Control.selected s) (ip : s.RIP = pc)
    (run : Engine.step P s (.run i) = .next u es) (a : Nat) :
    Control.gateByte u a = Control.gateByte s a :=
  (spec inv on ip run).1 a (fun write => write)

/-- Copy of `Sub.SealSite.phase_rsp` (private). -/
theorem phase_rsp {h s} (m : Control.MachineControl h s) (on : Control.selected s)
    (inside : 0x4011b1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4057e4) : s.regValue .rsp = 0x4479d0 :=
  BitVec.toNat_inj.mp (m.dispatcher.stack _ (Control.activeContext on.1 on.2) (.inl inside))

/-- Copy of `Receive.memLoad_of_gateBytes` (private, `WeightsControl`). -/
theorem memLoad_of_gateBytes {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    {a : BitVec 64} {n : Nat} {word : BitVec n}
    (lo : 0x408000 ≤ a.toNat) (hi : a.toNat + n / 8 ≤ 0x554728) (div8 : n % 8 = 0)
    (bytes : ∀ i < n / 8, Control.gateByte s (a.toNat + i) = some (storedByte word i)) :
    memLoad s.external a n = word := by
  apply memLoad_eq_of_memByte div8
  intro i hi'
  have actual := Receive.weights_bss_word_byte m active a (memLoad s.external a n) rfl i hi'
    (by omega) (by omega)
  have eq := Option.some.inj (actual.symm.trans (bytes i hi'))
  rw [← storedByte_memLoad s.external a i hi', eq]

/-- Copy of `Sub.SealSite.counter_encoding` (private). -/
theorem counter_encoding (w : BitVec 64) :
    littleBytes 8 w.toNat = octets ((List.range 8).map (storedByte w)) := by
  let bytes := (List.range 8).map (storedByte w)
  have len : bytes.length = 8 := by simp [bytes]
  have decoded : bytes.foldr (fun b acc => acc*256+b.toNat) 0 = w.toNat := by
    let b := storedByte w
    change [b 0,b 1,b 2,b 3,b 4,b 5,b 6,b 7].foldr _ _ = w.toNat
    simp only [List.foldr_cons,List.foldr_nil,b,storedByte,Nat.shiftRight_eq_div_pow,
      UInt8.toNat_ofNat',Nat.reduceMul,Nat.reducePow]
    have cap := w.isLt
    omega
  simpa only [decoded] using Crypto.littleBytes_of_fold bytes len

theorem seen_of_bytesAt {h s} (m : Control.MachineControl h s) (sel : Control.selected s)
    {addr : Nat} {b : ByteArray} (stored : bytesAt s addr b) : Seen s addr b := by
  obtain ⟨ref, _, sid⟩ := m.user sel
  obtain ⟨_, _, _, sp, _, vm, _⟩ := m.images.source
  exact Receive.observed_bytes_of_bytesAt (Option.get_mem ref.present) (sid ▸ vm) stored

theorem bytesAt_of_seen {h s} (m : Control.MachineControl h s) (sel : Control.selected s)
    {addr : Nat} {b : ByteArray} (seen : Seen s addr b) : bytesAt s addr b := by
  obtain ⟨ref, _, sid⟩ := m.user sel
  obtain ⟨_, _, _, sp, _, vm, _⟩ := m.images.source
  exact Receive.bytesAt_of_observed_bytes (Option.get_mem ref.present) (sid ▸ vm) seen

/-- The eight counter bytes from the little-endian counter in BSS. -/
theorem counter_of_little {h s} (m : Control.MachineControl h s) (sel : Control.selected s)
    {n : Nat} (small : n < 2^64) (stored : bytesAt s 0x5510d0 (littleBytes 8 n)) :
    ∀ k < 8, Control.gateByte s (0x5510d0 + k) = some (storedByte (BitVec.ofNat 64 n) k) := by
  have fromNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt small
  have encoded := counter_encoding (BitVec.ofNat 64 n)
  rw [fromNat] at encoded
  rw [encoded] at stored
  intro k hk
  have seen := seen_of_bytesAt m sel stored ⟨k, by simpa [octets] using hk⟩
  change Control.gateByte s (0x5510d0 + k) = some
    (((List.range 8).map (storedByte (BitVec.ofNat 64 n)))[k]'(by simpa using hk)) at seen
  rw [List.getElem_map, List.getElem_range] at seen
  exact seen

/-- The registers the instruction at `pc` keeps, from its register row. -/
theorem keptAt {pc : BitVec 64} {assigned : List Syntax.Reg}
    (row : Sub.Kept.regsAt pc.toNat = some assigned) {h s w i u es}
    (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = pc)
    (run : Engine.step P s (.run i) = .next u es) :
    ∀ r, r ∉ assigned → u.regValue r = s.regValue r :=
  Sub.Kept.regSpec_of_regsAt row inv sel (by rw [ip]) run

theorem be_bswap (n : Nat) (small : n < 2^64) :
    (Hpke.be 8 n).data.toList = (List.range 8).map (storedByte (bswapSpec (BitVec.ofNat 64 n))) := by
  simp only [Hpke.be, Standards.SECG.ECC.Encoding.natToOctets, Array.toList_map, Array.toList_range]
  apply List.map_congr_left
  intro i mem
  have hi : i < 8 := List.mem_range.mp mem
  rw [X86Proofs.storedByte_bswapSpec _ hi]
  apply UInt8.toNat_inj.mp
  simp [storedByte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.shiftRight_eq_div_pow,
    Nat.pow_mul, UInt8.toNat_ofNat', show 2 ^ 8 = 256 by decide]

/-- Copy of `Receive.cmpSpec_zf` (`LoadSym`). -/
theorem cmp_zf {n : Nat} (a b : BitVec n) : (cmpSpec a b).ZF = (a == b) := by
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

end ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
