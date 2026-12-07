import ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderRules

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.Format
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs LinuxUserProofs LinuxUserProofs.Bridge Census

private theorem wordsEqual {offset j n : Nat} (left : offset+j < 2^64) (right : offset+n < 2^64) :
    (word (offset+j) == word (offset+n)) = (j == n) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro eq
    have := congrArg BitVec.toNat eq
    simp only [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt left,Nat.mod_eq_of_lt right] at this
    omega
  · rintro rfl; rfl

theorem guardFirstIndex : Advance 0x402cb0 := by
  format_start
  obtain ⟨ax,dx,si,di,cx,_⟩ := facts
  format_pure F4011a0P06.row402cb0 to 0x402cb7 at j
  format_keep

theorem addressFirstByte : Advance 0x402cbd := by
  format_start
  obtain ⟨ax,dx,si,di,cx,_⟩ := facts
  format_pure F4011a0P06.row402cbd to 0x402cc1 at j
  have lea : u.regValue .r8 = (AddrMode.sib 2 (some 1) 0 .none).addr (attemptState s i.bits) 0 := eff.writes
  have br : AddrMode.reg64 2 (attemptState s i.bits) = s.regValue .rdx := rfl
  have cr : AddrMode.reg64 1 (attemptState s i.bits) = s.regValue .rcx := rfl
  have result : u.regValue .r8 = word (0x4510ca+j) := by
    rw [lea]
    simp only [AddrMode.addr, Disp.value, show (0 : BitVec 2).toNat = 0 by decide, BitVec.shiftLeft_zero,br,cr,dx,cx]
    rw [show (0x4510ca + word j + 0 : BitVec 64) = 0x4510ca + word j from BitVec.add_zero _]
    exact BitVec.ofNat_add_ofNat _ _
  format_keep

theorem advanceFirstPointer : Advance 0x402cdf := by
  format_start
  obtain ⟨atByte,ax,dx,si,di,cx,_⟩ := facts
  format_pure F4011a0P06.row402cdf to 0x402ce2 at j
  have add : u.regValue .r8 = s.regValue .r8 + 1 := eff.writes
  have result : u.regValue .r8 = word (0x4510ca+(j+1)) := by
    rw [add,atByte]
    apply (BitVec.ofNat_add_ofNat _ 1).trans
    exact congrArg word (by omega)
  format_keep

theorem compareFirstPointer : Advance 0x402ce2 := by
  format_start
  obtain ⟨atByte,ax,dx,si,di,cx,_⟩ := facts
  format_pure F4011a0P06.row402ce2 to 0x402ce5 at j
  have cmp : zero u = (cmpSpec (s.regValue .r8) (s.regValue .rsi)).ZF := eff.flags.2.2.2.1
  have ba := lengthBound (off := 0) full (by decide)
  have result : zero u = (j+1 == lengthAt req 0) := by
    rw [cmp,cmpSpec_ZF,atByte,si]
    exact wordsEqual (by omega) (by omega)
  format_keep

theorem advancePairIndex : Advance 0x402d09 := by
  format_start
  obtain ⟨atByte,ax,dx,si,di,cx,_⟩ := facts
  format_pure F4011a0P06.row402d09 to 0x402d0d at j
  have add : u.regValue .rcx = s.regValue .rcx + 2 := eff.writes
  have result : u.regValue .rcx = word (j+2) := by
    rw [add,cx]
    apply (BitVec.ofNat_add_ofNat _ 2).trans
    exact congrArg word (by omega)
  format_keep

theorem advancePairPointer : Advance 0x402d0d := by
  format_start
  obtain ⟨atByte,ax,dx,si,di,cx,_⟩ := facts
  format_pure F4011a0P06.row402d0d to 0x402d10 at (j+2)
  have add : u.regValue .r8 = s.regValue .r8 + 1 := eff.writes
  have result : u.regValue .r8 = word (0x4510ca+(j+2)) := by
    rw [add,atByte]
    apply (BitVec.ofNat_add_ofNat _ 1).trans
    exact congrArg word (by omega)
  format_keep

theorem comparePairPointer : Advance 0x402d10 := by
  format_start
  obtain ⟨atByte,ax,dx,si,di,cx,_⟩ := facts
  format_pure F4011a0P06.row402d10 to 0x402d13 at j
  have cmp : zero u = (cmpSpec (s.regValue .r8) (s.regValue .rsi)).ZF := eff.flags.2.2.2.1
  have ba := lengthBound (off := 0) full (by decide)
  have result : zero u = (j == lengthAt req 0) := by
    rw [cmp,cmpSpec_ZF,atByte,si]
    exact wordsEqual (by omega) (by omega)
  format_keep

theorem evenFirstCursor : Advance 0x402d15 := by
  format_start
  obtain ⟨ax,cx,_⟩ := facts
  format_pure F4011a0P06.row402d15 to 0x402d18 at j
  have mov : u.regValue .r13 = s.regValue .rcx := eff.writes
  have result := mov.trans cx
  format_keep

theorem lastPairIndex : Advance 0x402d18 := by
  format_start
  obtain ⟨ax,r13,_⟩ := facts
  format_pure F4011a0P06.row402d18 to 0x402d1b at j
  format_keep

theorem oddFirstCursor : Advance 0x4032c7 := by
  format_start
  obtain ⟨ax,cx,_⟩ := facts
  format_pure F4011a0P08.row4032c7 to 0x4032cb at j
  have lea : u.regValue .r13 = s.regValue .rcx + 1 := eff.writes
  have result : u.regValue .r13 = word (lengthAt req 0) := by
    rw [lea,cx,←guard]
    exact BitVec.ofNat_add_ofNat _ _
  format_keep

theorem guardFirstLF : Advance 0x4032cb := by
  format_start
  obtain ⟨ax,r13,_⟩ := facts
  format_pure F4011a0P08.row4032cb to 0x4032d2 at j
  format_keep

theorem guardSecondIndex : Advance 0x403310 := by
  format_start
  obtain ⟨ax,dx,cx,r13,_⟩ := facts
  format_pure F4011a0P08.row403310 to 0x403317 at j
  format_keep

theorem advanceSecondCursor : Advance 0x40333c := by
  format_start
  obtain ⟨ax,dx,cx,r13,_⟩ := facts
  format_pure F4011a0P08.row40333c to 0x40333f at j
  have add : u.regValue .r13 = s.regValue .r13 + 1 := eff.writes
  have result : u.regValue .r13 = word (lengthAt req 0+1+j+1) := by
    rw [add,r13]
    apply (BitVec.ofNat_add_ofNat _ 1).trans
    exact congrArg word (by omega)
  format_keep

theorem advanceSecondIndex : Advance 0x40333f := by
  format_start
  obtain ⟨ax,dx,cx,r13,_⟩ := facts
  format_pure F4011a0P08.row40333f to 0x403342 at (j+1)
  have add : u.regValue .rcx = s.regValue .rcx + 1 := eff.writes
  have result : u.regValue .rcx = word (j+1) := by
    rw [add,cx]
    apply (BitVec.ofNat_add_ofNat _ 1).trans
    exact congrArg word (by omega)
  format_keep

theorem compareSecondIndex : Advance 0x403342 := by
  format_start
  obtain ⟨ax,dx,cx,r13,_⟩ := facts
  format_pure F4011a0P08.row403342 to 0x403345 at j
  have cmp : zero u = (cmpSpec (s.regValue .rax) (s.regValue .rcx)).ZF := eff.flags.2.2.2.1
  have ba := lengthBound (off := 512) full (by decide)
  have result : zero u = (lengthAt req 512 == j) := by
    rw [cmp,cmpSpec_ZF,ax,cx]
    simpa only [Nat.zero_add] using wordsEqual (offset := 0) (j := lengthAt req 512) (n := j) (by omega) (by omega)
  format_keep

theorem guardFinalLF : Advance 0x403347 := by
  format_start
  obtain ⟨r13,_⟩ := facts
  format_pure F4011a0P08.row403347 to 0x40334e at j
  format_keep

end ProvableZdr.Gate.Proof.Sub.ChildSetup.Format
