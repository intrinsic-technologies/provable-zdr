/- Provenance: vendored with the crypto proofs (see gateway/crypto/). The crypto proofs took it
from the `X86Proofs/` library of lean-x86-proofs (November 2026); it was then ported to the
pinned lean-x86. It differs from the pinned lean-x86-proofs, so it is
kept here, under namespace `AesGcm.CFG` (renamed from the source's `X86Proofs`). Neither source
repository had a licence file. -/
import AesGcm.Proofs.CFG.Refine.Lemma.CallSlots
import Prelude.Memory
import AesGcm.Proofs.CFG.Refine.Lemma.Region
import AesGcm.Proofs.CFG.Refine.Lemma.Frame
import AesGcm.Proofs.CFG.Lift.Simulation

open _root_.X86Proofs

namespace AesGcm.CFG.Refine

open X86 X86.Machine X86.UserProcess AesGcm.CFG AesGcm.CFG.Lift Prelude _root_.X86Proofs

def Activation.ofEntry (s : RamState) (stackBytes : Nat) (ret : BitVec 64) : Activation where
  original := s.external
  rsp := s.regValue .rsp
  ret := ret
  low := BitVec.ofNat 64 ((s.regValue .rsp).toNat - stackBytes)
  rbx := s.regValue .rbx
  rbp := s.regValue .rbp
  r12 := s.regValue .r12
  r13 := s.regValue .r13
  r14 := s.regValue .r14
  r15 := s.regValue .r15
  rdi := s.regValue .rdi
  rsi := s.regValue .rsi
  rdx := s.regValue .rdx
  rcx := s.regValue .rcx
  r8 := s.regValue .r8
  r9 := s.regValue .r9
  mxcsr := (Operand.mxcsr : Operand 32).read s
  ftw := (Operand.ftw : Operand 16).read s
  fcw := (Operand.fcw : Operand 16).read s
  fs := s.FS

namespace Activation

variable {s : RamState} {stackBytes : Nat} {ret : BitVec 64}

theorem ofEntry_regs : ∀ r ∈ entryNumbers,
    (Reg.ofIndex r).read s = ⟨64, (ofEntry s stackBytes ret).entryReg r⟩ := by
  intro r hr
  simp only [entryNumbers, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl

theorem ofEntry_low_toNat :
    (ofEntry s stackBytes ret).low.toNat = (s.regValue .rsp).toNat - stackBytes := by
  change (BitVec.ofNat 64 ((s.regValue .rsp).toNat - stackBytes)).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (s.regValue .rsp).isLt; omega)]

theorem ofEntry_region_within (x : Nat) (hx : (ofEntry s stackBytes ret).region.Contains x) :
    (Stack.region s stackBytes).Contains x := by
  simp only [Activation.region, contains_iff, ofEntry_low_toNat] at hx
  rw [contains_iff]
  change (s.regValue .rsp).toNat - stackBytes ≤ x ∧
    x < (s.regValue .rsp).toNat - stackBytes +
      ((s.regValue .rsp).toNat + 8 - ((s.regValue .rsp).toNat - stackBytes))
  change _ ≤ x ∧ x < _ + ((s.regValue .rsp).toNat - _) at hx
  omega

end Activation

private theorem stack_start (s : RamState) (n : Nat) :
    (Stack.region s n).start = (s.regValue .rsp).toNat - n := rfl

private theorem stack_end (s : RamState) (n : Nat) :
    (Stack.region s n).start + (Stack.region s n).size = (s.regValue .rsp).toNat + 8 := by
  change (s.regValue .rsp).toNat - n + ((s.regValue .rsp).toNat + 8 - ((s.regValue .rsp).toNat - n))
    = _
  omega

theorem memLoad_returnSlot {s : RamState} {ret : BitVec 64}
    (h : (Stack.returnSlot s).Word64At s.external ret) :
    memLoad s.external (s.regValue .rsp) 64 = ret := by
  have h' := memLoad_of_word64At h
  rwa [show (Stack.returnSlot s).start = (s.regValue .rsp).toNat from rfl, BitVec.ofNat_toNat,
    BitVec.setWidth_eq] at h'

theorem FrameInfo.Pre.of_sysV {m : FrameInfo} {code : CodeMap} {s : RamState} {stackBytes : Nat}
    {ret : BitVec 64} {forbidden : BitVec 64 → Prop}
    (hrip : s.RIP = m.entry)
    (hstack : Stack.Valid s stackBytes) (hwindow : m.window ≤ stackBytes)
    (havoid : (Stack.region s stackBytes).Avoids forbidden)
    (hcode : ∀ x ∈ code, forbidden x.1)
    (htables : ∀ b : BitVec 64, ¬ PageTableEntriesApart b.toNat 1 → forbidden b)
    (hret : memLoad s.external (s.regValue .rsp) 64 = ret)
    (hretLow : ret.toNat < 2 ^ 32) (hretOutside : ∀ x ∈ code, x.1 ≠ ret)
    (hslots : ∀ c ∈ m.callSlots, Readable s.external c.1 8 ∧ memLoad s.external c.1 64 = c.2)
    (hspan : m.callSlots ≠ [] → ∀ a : BitVec 64, slotsLow m.callSlots ≤ a.toNat →
      a.toNat < slotsHigh m.callSlots → forbidden a)
    (hdf : RFLAGS.DirectionFlagClear s.RFLAGS) :
    m.Pre code (Activation.ofEntry s stackBytes ret) s := by
  have hbound : (Stack.region s stackBytes).Bounded := hstack.1
  have halloc : (Stack.region s stackBytes).Allocated s.external := hstack.2.1
  have hnu : stackBytes ≤ (s.regValue .rsp).toNat := hstack.2.2.1
  have hstart := stack_start s stackBytes
  have hend := stack_end s stackBytes
  have hrsp := (s.regValue .rsp).isLt
  refine
    { rip := hrip
      original := rfl
      regs := Activation.ofEntry_regs
      ret := hret
      retLow := hretLow
      retOutside := hretOutside
      slot := ?_
      window := fun hpos => ?_
      room := ?_
      align := hstack.2.2.2
      callSlots := hslots
      callSlotsApart := fun hne => ?_
      df := hdf
      mxcsr := rfl
      ftw := rfl
      fcw := rfl
      fs := rfl }
  · change Readable s.external (s.regValue .rsp) 8
    exact Readable.of_allocated hbound halloc (by rw [hstart]; omega) (by omega)
  · change Writable code s.external (s.regValue .rsp - BitVec.ofNat 64 m.window) m.window
    have hle : BitVec.ofNat 64 m.window ≤ s.regValue .rsp := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have hw : (s.regValue .rsp - BitVec.ofNat 64 m.window).toNat =
        (s.regValue .rsp).toNat - m.window := by
      rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact Writable.of_avoids hbound halloc havoid hcode htables (by rw [hw, hstart]; omega)
      (by rw [hw]; omega) hpos
  · change (Activation.ofEntry s stackBytes ret).low.toNat + m.window ≤ (s.regValue .rsp).toNat
    rw [Activation.ofEntry_low_toNat]
    omega
  · have hhi : slotsHigh m.callSlots ≤ 2 ^ 32 :=
      FrameInfo.slotsHigh_le fun c hc => (hslots c hc).1.low
    have hlt := FrameInfo.slotsLow_lt_slotsHigh hne
    have h := apart_of_avoids havoid (hspan hne) (by omega) hlt (by omega)
    change slotsHigh m.callSlots + m.window ≤ (s.regValue .rsp).toNat ∨
      (s.regValue .rsp).toNat ≤ slotsLow m.callSlots
    omega

end AesGcm.CFG.Refine
