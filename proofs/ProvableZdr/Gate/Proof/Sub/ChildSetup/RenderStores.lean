import ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderStage
import ProvableZdr.Gate.Proof.Sub.Port.AttestEncoderPayload
import ProvableZdr.Gate.Census.Rows.F4011a0P08

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86.UserProcess X86Proofs LinuxUserProofs LinuxUserProofs.Bridge CallSetup Census

/-- One byte changes. This also preserves unread request bytes when the formatter appends output. -/
def PutByte (before after : KernelState) (address : Nat) (value : UInt8) : Prop :=
  Control.gateByte after address = some value ∧
  ∀ a, a ≠ address → Control.gateByte after a = Control.gateByte before a

private theorem putByte {h s w i u es} (row : FastEffectSite)
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = row.pc)
    (run : Engine.step P s (.run i) = .next u es) {addr : Nat} {b : UInt8}
    (store : (row.effect (attemptState s i.bits)).writes.flatMap writeBytes = [(addr,b)])
    (lower : 0x408000 ≤ addr) (upper : addr < 0x554728) : PutByte s u addr b := by
  have m := inv.endpoint.refined.machine
  obtain ⟨_, ext⟩ := WriteCensus.fastStepExactBacking row m sel pc run
  rw [store] at ext
  refine ⟨AttestEnc.gateByte_of_store_hit (earlier := []) (suffix := []) m sel ext rfl
    (by simp) lower upper, ?_⟩
  intro a ne
  apply Receive.gateByte_applyByteStores_outside m sel ext
  intro x mem
  obtain rfl := List.mem_singleton.mp mem
  exact Ne.symm ne

private theorem slot {sp index disp : BitVec 64} {extra : Nat}
    (stack : sp = 0x4479d0) (displacement : disp.toNat = 0x1e0 + extra)
    (small : index.toNat + extra < 0x3fe) :
    ((sp + index + disp + BitVec.ofNat 64 0).toNat) = 0x447bb0 + index.toNat + extra := by
  rw [stack, BitVec.add_zero, BitVec.toNat_add, BitVec.toNat_add, displacement]
  change ((0x4479d0 + index.toNat) % 2^64 + _) % 2^64 = _
  omega

/-- Store the next byte of the first field, using each of the two unrolled store sites. -/
theorem firstFieldStore {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP = 0x402cd7 ∨ s.RIP = 0x402d01) :
    let offset := if s.RIP = 0x402cd7 then 0 else 1
    PutByte s u (0x447bb0 + (s.regValue .rcx).toNat + offset) (UInt8.ofNat ((s.regValue .r9).setWidth 8).toNat) := by
  have st := firstFormatStage inv src sel (by rcases pc with eq | eq <;> rw [eq] <;> decide)
  have bound := (st.hrcxBody (by rcases pc with eq | eq <;> rw [eq] <;> decide)).1
  have base : AddrMode.reg64 4 (attemptState s i.bits) = s.regValue .rsp := by
    simp [AddrMode.reg64, State.regValue, Syntax.Reg.fin, gprIndex] <;> rfl
  have index : AddrMode.reg64 1 (attemptState s i.bits) = s.regValue .rcx := by
    simp [AddrMode.reg64, State.regValue, Syntax.Reg.fin, gprIndex] <;> rfl
  rcases pc with p | p
  · simp only [p, ite_true]
    apply putByte F4011a0P06.row402cd7 inv sel p run _ (by omega) (by omega)
    change [(_, (UInt8.ofNat ((s.regValue .r9).setWidth 8).toNat))] = _
    simp only [AddrMode.addr, Disp.value, show (0 : BitVec 2).toNat = 0 from rfl, BitVec.shiftLeft_zero, base, index]
    rw [show (0x1e0 : BitVec 32).signExtend 64 = 0x1e0 by decide, slot (index := s.regValue .rcx) (disp := 0x1e0) (extra := 0) st.rsp (by decide) (by omega)]
  · simp only [p, show (0x402d01 : BitVec 64) ≠ 0x402cd7 by decide, ite_false]
    apply putByte F4011a0P06.row402d01 inv sel p run _ (by omega) (by omega)
    change [(_, (UInt8.ofNat ((s.regValue .r9).setWidth 8).toNat))] = _
    simp only [AddrMode.addr, Disp.value, show (0 : BitVec 2).toNat = 0 from rfl, BitVec.shiftLeft_zero, base, index]
    rw [show (0x1e1 : BitVec 32).signExtend 64 = 0x1e1 by decide, slot (index := s.regValue .rcx) (disp := 0x1e1) (extra := 1) st.rsp (by decide) (by omega)]

/-- The second loop stores SIL. Both field terminators store the literal LF. -/
theorem secondFieldStore {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP = 0x4032d8 ∨ s.RIP = 0x403334 ∨ s.RIP = 0x403354) :
    PutByte s u (0x447bb0 + (s.regValue .r13).toNat)
      (if s.RIP = 0x403334 then (UInt8.ofNat ((s.regValue .rsi).setWidth 8).toNat) else 10) := by
  have st := secondFormatStage inv src sel (by rcases pc with eq | eq | eq <;> rw [eq] <;> decide)
  have bound := st.hr13Lt (by rcases pc with eq | eq | eq <;> rw [eq] <;> decide)
  have atSlot := slot (index := s.regValue .r13) (disp := 0x1e0) (extra := 0) st.rsp (by decide) (by omega)
  have base : AddrMode.reg64 4 (attemptState s i.bits) = s.regValue .rsp := by
    simp [AddrMode.reg64, State.regValue, Syntax.Reg.fin, gprIndex] <;> rfl
  have index : AddrMode.reg64 13 (attemptState s i.bits) = s.regValue .r13 := by
    simp [AddrMode.reg64, State.regValue, Syntax.Reg.fin, gprIndex] <;> rfl
  rcases pc with p | p | p
  · rw [p, ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
    apply putByte F4011a0P08.row4032d8 inv sel p run _ (by omega) (by omega)
    change [(_, (10 : UInt8))] = _
    simp only [storeAddrAt, AddrMode.addr, Disp.value, show (0 : BitVec 2).toNat = 0 from rfl, BitVec.shiftLeft_zero, base, index]
    rw [show (0x1e0 : BitVec 32).signExtend 64 = 0x1e0 by decide, atSlot, Nat.add_zero]
  · rw [p, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    apply putByte F4011a0P08.row403334 inv sel p run _ (by omega) (by omega)
    change [(_, (UInt8.ofNat ((s.regValue .rsi).setWidth 8).toNat))] = _
    simp only [AddrMode.addr, Disp.value, show (0 : BitVec 2).toNat = 0 from rfl, BitVec.shiftLeft_zero, base, index]
    rw [show (0x1e0 : BitVec 32).signExtend 64 = 0x1e0 by decide, atSlot, Nat.add_zero]
  · rw [p, ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
    apply putByte F4011a0P08.row403354 inv sel p run _ (by omega) (by omega)
    change [(_, (10 : UInt8))] = _
    simp only [storeAddrAt, AddrMode.addr, Disp.value, show (0 : BitVec 2).toNat = 0 from rfl, BitVec.shiftLeft_zero, base, index]
    rw [show (0x1e0 : BitVec 32).signExtend 64 = 0x1e0 by decide, atSlot, Nat.add_zero]

end ProvableZdr.Gate.Proof.Sub.ChildSetup
