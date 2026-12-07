import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
import ProvableZdr.Gate.Contracts.CallSetup.DispatcherSource
import ProvableZdr.Gate.Contracts.Receive.LoadBlock
import ProvableZdr.Gate.Contracts.Receive.LoadSlot
import ProvableZdr.Gate.Contracts.Receive.WeightsHeader
import ProvableZdr.Gate.Census.Rows.F400980P1
import ProvableZdr.Gate.Census.Rows.F400014
import ProvableZdr.Gate.Census.Rows.F4011a0P00
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400980P1
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400014
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P00
import ProvableZdr.Gate.Proof.WriteCensus.SpecialRows
import ProvableZdr.Gate.Proof.Sub.SealSite.Nonce
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthSrc
import ProvableZdr.Gate.Proof.ReceiveChunks
import ProvableZdr.Gate.Proof.ReceiveWeightsWord
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.StartOrigin

/-! # Data of the REQ/END walk

`Launch/StartWalk.lean` walks PID 1 forward from the REQ/END entry `0x400e89` to the `je` at
`0x400eaf`, through `record_phase`, `gate_phase`'s REQ/END arm, the AES call at `0x401256` and back.
This file has the data the walk carries.

* `Ghost`: the activation's constants. `r0` is `%r12` at the entry, so `r0`'s low half is the frame
  kind (2 for REQ, 6 for END). For a REQ, `keys`, `index` and `body` are those of K
  (`ReqEntryArrival`), whose memory facts at the entry state `s0` are `ReqIn`.
* `Front g j s`: the facts at position `j` of the straight path `frontPC` from `0x400e89` to the
  AES call, as SealSite's `Carried`. Facts used only for a REQ sit in `FrontReq`, under `g.K2`.
* `Slot g s`: the word `record_phase` pushed at `0x400014`, which `pop %r12` at `0x400028` restores.

Helpers marked as copies are private lemmas of the main proof, copied verbatim. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Start
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs CallSetup Census CryptoBridge WriteCensus

/-! ### The activation -/

structure Ghost where
  /-- `%r12` at the entry `0x400e89`. -/
  r0 : BitVec 64
  /-- The entry state. -/
  s0 : KernelState
  keys : Keys
  index : Nat
  body : ByteArray

namespace Ghost

/-- The frame kind: `%r12d` at the entry. -/
abbrev kd (g : Ghost) : BitVec 32 := g.r0.setWidth 32

/-- The activation handles a REQ frame. -/
abbrev K2 (g : Ghost) : Prop := g.kd = 2

/-- The REQ frame opens. -/
abbrev ok (g : Ghost) : Prop := (openReq g.keys g.index ⟨2, g.body⟩).isSome = true

/-- What the walk proves at the launch header: a REQ activation opened its frame. -/
abbrev Good (g : Ghost) : Prop := g.K2 → g.ok

end Ghost

/-- The bytes of `b` at `addr`, as PID 1 reads them. -/
def Seen (s : KernelState) (addr : Nat) (b : ByteArray) : Prop :=
  ∀ i : Fin b.data.toList.length, Control.gateByte s (addr + i.val) = some b.data.toList[i]

/-- The REQ inputs at the entry state, from K. -/
structure ReqIn (g : Ghost) : Prop where
  body : Seen g.s0 0x4510c0 g.body
  req : Seen g.s0 0x451060 g.keys.req
  rep : Seen g.s0 0x451070 g.keys.rep
  reqSize : g.keys.req.size = 16
  repSize : g.keys.rep.size = 16
  counter : ∀ k < 8, Control.gateByte g.s0 (0x5510d0 + k) = some (storedByte (BitVec.ofNat 64 g.index) k)
  small : g.index < 2^64
  size : g.body.size = 1048

/-- The static facts of the activation. -/
structure Wf (g : Ghost) : Prop where
  kind : g.kd = 2 ∨ g.kd = 6
  req : g.K2 → ReqIn g

/-- PID 1's BSS from the session base to the counter is that of the entry state. -/
def Snap (g : Ghost) (s : KernelState) : Prop :=
  ∀ a, 0x451060 ≤ a → a < 0x5510d8 → Control.gateByte s a = Control.gateByte g.s0 a

/-- `record_phase`'s saved `%r12` (`push %r12` at `0x400014`, `%rsp = 0x44bf98`). -/
def Slot (g : Ghost) (s : KernelState) : Prop :=
  ∀ k < 8, Control.gateByte s (0x44bf90 + k) = some (storedByte g.r0 k)

/-- The nonce's domain word at `phaseSP + 0x1e0` (stored at `0x4011ff`). -/
def NonceLo (s : KernelState) : Prop :=
  ∀ k < 4, Control.gateByte s (0x447bb0 + k) = some (storedByte (0 : BitVec 32) k)

/-- The nonce's counter word at `phaseSP + 0x1e4` (stored at `0x401206`). -/
def NonceHi (g : Ghost) (s : KernelState) : Prop :=
  ∀ k < 8, Control.gateByte s (0x447bb4 + k) = some (storedByte (bswapSpec (BitVec.ofNat 64 g.index)) k)

abbrev flags (s : KernelState) : StatusFlags := StatusFlags.ofRFLAGS s.RFLAGS

/-! ### The front path -/

/-- `0x400e89 … 0x400e9d` in `gate_main`, `0x400014 … 0x400020` in `record_phase`, `0x4011a0 …
0x4011c0` in `gate_phase`'s prologue, then the REQ/END arm `0x4011c7 … 0x401256`. -/
def frontPCs : List (BitVec 64) :=
  [0x400e89, 0x400e90, 0x400e97, 0x400e9a, 0x400e9d,
   0x400014, 0x400016, 0x400019, 0x400020,
   0x4011a0, 0x4011a1, 0x4011a3, 0x4011a5, 0x4011a7, 0x4011a9, 0x4011aa, 0x4011b1, 0x4011b4,
   0x4011b7, 0x4011ba, 0x4011c0,
   0x4011c7, 0x4011ca, 0x4011d1, 0x4011d8, 0x4011dc, 0x4011e3, 0x4011e6, 0x4011ed, 0x4011f3,
   0x4011f5, 0x4011f8, 0x4011fc, 0x4011ff, 0x401206, 0x40120e, 0x401212, 0x401219, 0x40121f,
   0x401223, 0x401229, 0x40122c, 0x40122f, 0x401236, 0x40123d, 0x401245, 0x40124a, 0x40124d,
   0x401250, 0x401253, 0x401256]

abbrev frontPC (j : Nat) : BitVec 64 := frontPCs.getD j 0

/-- Register `r` holds `v g` at the front positions `lo … hi`. -/
structure Fact where
  r : Syntax.Reg
  lo : Nat
  hi : Nat
  v : Ghost → BitVec 64

/-- The register facts of every activation. -/
def facts : List Fact :=
  [⟨.r12, 0, 5, (·.r0)⟩, ⟨.rdi, 1, 16, fun _ => 0x44e040⟩, ⟨.rbx, 17, 43, fun _ => 0x44e040⟩,
   ⟨.rax, 24, 24, fun _ => 0x4072c6⟩,
   ⟨.rbx, 44, 50, fun _ => 0x451060⟩, ⟨.r14, 43, 50, fun _ => 0x4510c8⟩,
   ⟨.r8, 49, 50, fun _ => 0x4510c8⟩]

/-- The register facts of a REQ activation. -/
def reqFacts : List Fact :=
  [⟨.r14, 0, 3, fun _ => 1048⟩, ⟨.rcx, 4, 45, fun _ => 1048⟩, ⟨.rcx, 46, 50, fun _ => 15⟩,
   ⟨.rax, 25, 47, fun _ => 0x4072c6⟩, ⟨.rsi, 26, 26, fun g => BitVec.ofNat 64 g.index⟩,
   ⟨.rsi, 27, 34, fun g => bswapSpec (BitVec.ofNat 64 g.index)⟩, ⟨.rdi, 30, 33, fun _ => 0⟩,
   ⟨.r15, 36, 50, fun _ => 1040⟩, ⟨.rsi, 45, 50, fun _ => 0x447bb0⟩,
   ⟨.rdi, 47, 50, fun _ => 0x451060⟩, ⟨.rdx, 48, 50, fun _ => 0x4072c6⟩, ⟨.r9, 50, 50, fun _ => 1040⟩]

/-- The facts of `L` in force at position `j`. -/
def Holds (L : List Fact) (g : Ghost) (j : Nat) (s : KernelState) : Prop :=
  ∀ f ∈ L, f.lo ≤ j → j ≤ f.hi → s.regValue f.r = f.v g

/-- No fact of `L` that is in force at `j` and still at `j + 1` names a register of `assigned`. -/
def Safe (L : List Fact) (j : Nat) (assigned : List Syntax.Reg) : Bool :=
  L.all fun f => !(decide (f.lo ≤ j) && decide (j + 1 ≤ f.hi)) || !assigned.contains f.r

/-- No fact of `L` starts at `j + 1`. -/
def NoneNew (L : List Fact) (j : Nat) : Bool := L.all fun f => f.lo != j + 1

theorem Holds.step {L : List Fact} {g : Ghost} {j : Nat} {s u : KernelState} {assigned : List Syntax.Reg}
    (old : Holds L g j s) (kept : ∀ r, r ∉ assigned → u.regValue r = s.regValue r)
    (safe : Safe L j assigned = true)
    (fresh : ∀ f ∈ L, f.lo = j + 1 → u.regValue f.r = f.v g) : Holds L g (j + 1) u := by
  intro f mem lo hi
  by_cases start : f.lo = j + 1
  · exact fresh f mem start
  · have ok := List.all_eq_true.mp safe f mem
    have notIn : f.r ∉ assigned := by
      simpa [show f.lo ≤ j by omega, hi] using ok
    exact (kept _ notIn).trans (old f mem (by omega) (by omega))

theorem fresh_none {L : List Fact} {g : Ghost} {j : Nat} {u : KernelState} (none : NoneNew L j = true) :
    ∀ f ∈ L, f.lo = j + 1 → u.regValue f.r = f.v g := by
  intro f mem eq
  have ok := List.all_eq_true.mp none f mem
  simp [eq] at ok

theorem Holds.get {L : List Fact} {g : Ghost} {j : Nat} {s : KernelState} (old : Holds L g j s)
    {r : Syntax.Reg} {lo hi : Nat} {v : Ghost → BitVec 64} (mem : ⟨r, lo, hi, v⟩ ∈ L)
    (inside : lo ≤ j ∧ j ≤ hi) : s.regValue r = v g :=
  old _ mem inside.1 inside.2

/-- The REQ facts at front position `j` that are not plain register values. -/
structure FrontReq (g : Ghost) (j : Nat) (s : KernelState) : Prop where
  regs : Holds reqFacts g j s
  zf0 : 22 ≤ j → j ≤ 24 → condHolds 4 (flags s) = false
  check : j = 28 → condHolds 5 (flags s) = false → g.body.extract 0 8 = Hpke.be 8 g.index
  counter : 29 ≤ j → g.body.extract 0 8 = Hpke.be 8 g.index
  zf1 : j = 31 → condHolds 4 (flags s) = false
  lo : 34 ≤ j → NonceLo s
  hi : 35 ≤ j → NonceHi g s

/-- The facts at front position `j`. -/
structure Front (g : Ghost) (j : Nat) (s : KernelState) : Prop where
  regs : Holds facts g j s
  snap : Snap g s
  slot : 6 ≤ j → Slot g s
  rdx : 3 ≤ j → j ≤ 47 → (s.regValue .rdx).setWidth 32 = g.kd
  ax : 18 ≤ j → j ≤ 20 → s.regValue .rax = 1 ∨ s.regValue .rax = 5
  ja : j = 19 → condHolds 7 (flags s) = false
  req : g.K2 → FrontReq g j s

/-! ### Helpers (copied) -/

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
  have actual := Receive.weights_bss_word_byte m active a (memLoad s.external a n) rfl i hi' (by omega) (by omega)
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

/-! ### Byte transport -/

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

theorem seen_of_same {s t : KernelState} {addr : Nat} {b : ByteArray} (seen : Seen s addr b)
    (same : ∀ i < b.data.toList.length, Control.gateByte t (addr + i) = Control.gateByte s (addr + i)) :
    Seen t addr b := fun i => (same i.val i.isLt).trans (seen i)

/-- The eight counter bytes from K's little-endian form. -/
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

/-- A step that keeps PID 1's BSS from the session base to the counter keeps `Snap`. -/
theorem Snap.step {g : Ghost} {s u : KernelState} (snap : Snap g s)
    (same : ∀ a, 0x451060 ≤ a → a < 0x5510d8 → Control.gateByte u a = Control.gateByte s a) :
    Snap g u := fun a lo hi => (same a lo hi).trans (snap a lo hi)

theorem Slot.step {g : Ghost} {s u : KernelState} (slot : Slot g s)
    (same : ∀ a, 0x44bf90 ≤ a → a < 0x44bf98 → Control.gateByte u a = Control.gateByte s a) :
    Slot g u := fun k hk => (same _ (by omega) (by omega)).trans (slot k hk)

theorem NonceLo.step {s u : KernelState} (lo : NonceLo s)
    (same : ∀ a, 0x447bb0 ≤ a → a < 0x447bb4 → Control.gateByte u a = Control.gateByte s a) :
    NonceLo u := fun k hk => (same _ (by omega) (by omega)).trans (lo k hk)

theorem NonceHi.step {g : Ghost} {s u : KernelState} (hi : NonceHi g s)
    (same : ∀ a, 0x447bb4 ≤ a → a < 0x447bbc → Control.gateByte u a = Control.gateByte s a) :
    NonceHi g u := fun k hk => (same _ (by omega) (by omega)).trans (hi k hk)

/-! ### Front positions -/

theorem frontPC_lt {j : Nat} (hj : j < 51) : frontPC j ∈ frontPCs := by
  have : j < frontPCs.length := by simp [frontPCs]; omega
  simp only [frontPC, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this, Option.getD_some]
  exact List.getElem_mem this

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Start
