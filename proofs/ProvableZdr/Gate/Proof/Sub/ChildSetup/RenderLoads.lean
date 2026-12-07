import ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderStores
import ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderFieldLayout

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86.UserProcess X86Proofs LinuxUserProofs LinuxUserProofs.Bridge CallSetup Census

/-- Request bytes stay readable while either field is being copied. -/
def RequestBytes (s : KernelState) (req : ByteArray) : Prop :=
  ∀ j < req.size, Control.gateByte s (0x4510c8 + j) = some req[j]!

theorem RequestBytes.of_bytesAt {s req} (source : bytesAt s 0x4510c8 req) : RequestBytes s req := by
  intro j lt
  rw [getElem!_pos req j lt]
  cases pid : s.external.task? pid1 with
  | none => simp [bytesAt, memory, pid] at source
  | some t =>
    cases vm : s.external.space? t.space with
    | none => simp [bytesAt, memory, pid, vm] at source
    | some sp =>
      have byte := Receive.observed_bytes_of_bytesAt pid vm source ⟨j, by simpa only [Array.length_toList, ByteArray.size] using lt⟩
      have idx : j < req.data.toList.length := by simpa only [Array.length_toList, ByteArray.size] using lt
      change Control.gateByte s (0x4510c8 + j) = some (req.data.toList[j]'idx) at byte
      simpa only [Array.getElem_toList, ByteArray.getElem_eq_getElem_data] using byte

theorem RequestBytes.of_put {s u req addr b} (source : RequestBytes s req)
    (put : PutByte s u addr b) (before : addr < 0x4510c8) : RequestBytes u req :=
  fun j lt => (put.2 _ (by omega)).trans (source j lt)

private theorem loadByte {s : KernelState} {a : BitVec 64} {b : UInt8} (sel : Control.selected s)
    (present : Control.gateByte s a.toNat = some b) : memLoad s.external a 8 = b.toBitVec := by
  apply memLoad_eq_of_memByte (by decide)
  intro j bound
  obtain rfl : j = 0 := by change j < 1 at bound; omega
  simpa [storedByte] using Launch.selected_gateByte_memByte sel present

theorem RequestBytes.loadLength {s req off} (source : RequestBytes s req) (sel : Control.selected s)
    {a : BitVec 64} (addr : a.toNat = 0x4510c8 + off) (bounded : off ≤ 512)
    (full : off + 2 ≤ req.size) : memLoad s.external a 16 = rawFieldLength req off := by
  apply memLoad_eq_of_memByte (by decide)
  intro j bound
  change j < 2 at bound
  have pos : (a + BitVec.ofNat 64 j).toNat = 0x4510c8 + (off + j) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2^64 by omega), addr, Nat.mod_eq_of_lt (by omega)]
    omega
  have byte := Launch.selected_gateByte_memByte sel (pos.symm ▸ source (off+j) (by omega))
  have lo := req[off]!.toNat_lt
  have hi := req[off+1]!.toNat_lt
  apply UInt8.toNat_inj.mp
  rw [byte]
  unfold rawFieldLength storedByte
  rw [BitVec.toNat_append_eq_mul_add]
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    simp only [Nat.add_zero, UInt8.toNat_ofNat', UInt8.toNat_toBitVec, Nat.shiftRight_eq_div_pow,
      Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mul_one, Nat.reducePow] <;> omega

/-- The two measured field-header loads read the raw little-endian words from the authenticated request. -/
theorem formatLengthLoad {h s w i u es req} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (source : RequestBytes s req) (full : req.size = 1024) (pc : s.RIP = 0x402c68 ∨ s.RIP = 0x4032e4) :
    (if s.RIP = 0x402c68 then u.regValue .rdx else u.regValue .rcx) =
      (rawFieldLength req (if s.RIP = 0x402c68 then 0 else 512)).setWidth 64 := by
  rcases pc with at_ | at_
  · have st := firstFormatStage inv src sel (by rw [at_]; decide)
    obtain ⟨eff, _⟩ := WriteCensus.fastStepExactBacking F4011a0P06.row402c68 inv.endpoint.refined.machine sel at_ run
    simp only [at_, ite_true]
    have reg : u.regValue .rdx = (memLoad s.external ((s.regValue .rbx) + 0x3088) 16).setWidth 64 := eff.writes
    rw [reg, st.rbx, source.loadLength sel (off := 0) (by decide) (by decide) (by omega)]
  · have st := secondFormatStage inv src sel (by rw [at_]; decide)
    obtain ⟨eff, _⟩ := WriteCensus.fastStepExactBacking F4011a0P08.row4032e4 inv.endpoint.refined.machine sel at_ run
    simp only [at_, show (0x4032e4 : BitVec 64) ≠ 0x402c68 by decide, ite_false]
    have reg : u.regValue .rcx = (memLoad s.external ((s.regValue .rbx) + 0x3288) 16).setWidth 64 := eff.writes
    rw [reg, st.rbx, source.loadLength sel (off := 512) (by decide) (by decide) (by omega)]

/-- Each of the first loop's two unrolled loads reads the byte selected by R8. -/
theorem firstFormatLoad {h s w i u es req j} (inv : Invariant installed h s w)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (source : RequestBytes s req) (bound : 2+j < req.size)
    (addr : (s.regValue .r8).toNat = 0x4510c8 + (2+j)) (pc : s.RIP = 0x402cc1 ∨ s.RIP = 0x402ceb) :
    u.regValue .r9 = req[2+j]!.toBitVec.setWidth 64 := by
  have loaded := loadByte sel (addr.symm ▸ source (2+j) bound)
  rcases pc with at_ | at_
  · obtain ⟨eff, _⟩ := WriteCensus.fastStepExactBacking F4011a0P06.row402cc1 inv.endpoint.refined.machine sel at_ run
    have reg : u.regValue .r9 = (memLoad s.external ((s.regValue .r8) + 0) 8).setWidth 64 := eff.writes
    rw [reg, show (s.regValue .r8 + 0 : BitVec 64) = s.regValue .r8 from BitVec.add_zero _, loaded]
  · obtain ⟨eff, _⟩ := WriteCensus.fastStepExactBacking F4011a0P06.row402ceb inv.endpoint.refined.machine sel at_ run
    have reg : u.regValue .r9 = (memLoad s.external ((s.regValue .r8) + 0) 8).setWidth 64 := eff.writes
    rw [reg, show (s.regValue .r8 + 0 : BitVec 64) = s.regValue .r8 from BitVec.add_zero _, loaded]

set_option maxRecDepth 8192 in
/-- The second loop indexes its authenticated field directly from RBX and RCX. -/
theorem secondFormatLoad {h s w i u es req} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (source : RequestBytes s req) (full : req.size = 1024) (bound : (s.regValue .rcx).toNat < 510)
    (pc : s.RIP = 0x40331d) :
    u.regValue .rsi = req[514+(s.regValue .rcx).toNat]!.toBitVec.setWidth 64 := by
  have st := secondFormatStage inv src sel (by rw [pc]; decide)
  obtain ⟨eff, _⟩ := WriteCensus.fastStepExactBacking F4011a0P08.row40331d inv.endpoint.refined.machine sel pc run
  have reg : u.regValue .rsi =
      (memLoad s.external ((AddrMode.sib 3 (some 1) 0 (.d32 0x328a)).addr (attemptState s i.bits) 0) 8).setWidth 64 := eff.writes
  have base : AddrMode.reg64 3 (attemptState s i.bits) = s.regValue .rbx := rfl
  have index : AddrMode.reg64 1 (attemptState s i.bits) = s.regValue .rcx := rfl
  have addr : ((AddrMode.sib 3 (some 1) 0 (.d32 0x328a)).addr (attemptState s i.bits) 0).toNat =
      0x4510c8 + (514+(s.regValue .rcx).toNat) := by
    simp only [AddrMode.addr, Disp.value, show (0 : BitVec 2).toNat = 0 by decide, BitVec.shiftLeft_zero,
      base, index, st.rbx, show (0x328a : BitVec 32).signExtend 64 = 0x328a by decide, BitVec.toNat_add]
    change ((0x44e040 + _) % 2^64 + 0x328a) % 2^64 = _
    omega
  rw [reg, loadByte sel (addr.symm ▸ source _ (by omega))]

end ProvableZdr.Gate.Proof.Sub.ChildSetup
