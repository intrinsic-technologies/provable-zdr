import ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderRules

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.Format
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs LinuxUserProofs LinuxUserProofs.Bridge Census

theorem loadFirstLength : Advance 0x402c68 := by
  format_start
  have result := formatLengthLoad inv src sel run old.input full (.inl pc)
  simp only [pc] at result
  format_pure F4011a0P06.row402c68 to 0x402c6f at j
  format_keep

theorem copyFirstLength : Advance 0x402c6f := by
  format_start
  obtain ⟨dx,_⟩ := facts
  format_pure F4011a0P06.row402c6f to 0x402c71 at j
  have mov : u.regValue .rsi = ((s.regValue .rdx).setWidth 32).setWidth 64 := eff.writes
  have result : u.regValue .rsi = (rawFieldLength req 0).setWidth 64 := by
    rw [mov, ‹s.regValue .rdx = _›]
    simp
  format_keep

theorem rotateFirstLength : Advance 0x402c71 := by
  format_start
  obtain ⟨dx,si,_⟩ := facts
  format_pure F4011a0P06.row402c71 to 0x402c75 at j
  have rol : u.regValue .rsi = mergeGPR 16 (((s.regValue .rsi).setWidth 16).rotateLeft 8) (s.regValue .rsi) := eff.writes
  have result : u.regValue .rsi = (rotated req 0).setWidth 64 := by
    rw [rol, ‹s.regValue .rsi = _›]
    simpa using mergeRot (rawFieldLength req 0)
  format_keep


theorem extendFirstLength : Advance 0x402c75 := by
  format_start
  obtain ⟨dx,si,_⟩ := facts
  format_pure F4011a0P06.row402c75 to 0x402c78 at j
  have mov : u.regValue .rax = ((s.regValue .rsi).setWidth 16).setWidth 64 := eff.writes
  have result : u.regValue .rax = (rotated req 0).setWidth 64 := by
    rw [mov,si]
    simp
  format_keep

theorem compareFirstLength : Advance 0x402c78 := by
  format_start
  obtain ⟨dx,si,ax,_⟩ := facts
  format_pure F4011a0P06.row402c78 to 0x402c7d at j
  have cmp : carry u = decide (((s.regValue .rax).setWidth 32).toNat < 510) := eff.flags.1
  have result : carry u = decide ((rotated req 0).toNat < 510) := by
    rw [cmp,ax]
    simp only [BitVec.toNat_setWidth, Nat.reducePow]
    have := (rotated req 0).isLt
    rw [Nat.mod_eq_of_lt (by omega : (rotated req 0).toNat < 18446744073709551616),
      Nat.mod_eq_of_lt (by omega : (rotated req 0).toNat < 4294967296)]
  format_keep

theorem setFirstCeiling : Advance 0x402c7d := by
  format_start
  obtain ⟨dx,si,cf,_⟩ := facts
  format_pure F4011a0P06.row402c7d to 0x402c82 at j
  have result : u.regValue .rax = 510 := eff.writes
  format_keep

theorem setFirstLimit : Advance 0x402c82 := by
  format_start
  obtain ⟨dx,si,ax,cf,_⟩ := facts
  format_pure F4011a0P06.row402c82 to 0x402c87 at j
  have result : u.regValue .rcx = 510 := eff.writes
  format_keep

theorem capFirstLength : Advance 0x402c87 := by
  format_start
  obtain ⟨dx,si,ax,cx,cf,_⟩ := facts
  format_pure F4011a0P06.row402c87 to 0x402c8a at j
  have mov : u.regValue .rcx = (if carry s then (s.regValue .rsi).setWidth 32
      else (s.regValue .rcx).setWidth 32).setWidth 64 := eff.writes
  have result : u.regValue .rcx = word (lengthAt req 0) := by
    rw [mov, cf, cx, si, lengthAt, promptFieldLength (by omega)]
    simpa using capSelect (rotated req 0)
  format_keep

theorem testFirstLength : Advance 0x402c8a := by
  format_start
  obtain ⟨dx,ax,cx,_⟩ := facts
  format_pure F4011a0P06.row402c8a to 0x402c8d at j
  have test : zero u = ((((s.regValue .rdx).setWidth 16) &&& ((s.regValue .rdx).setWidth 16)) == 0) := eff.flags.2.2.2.1
  have result : zero u = (lengthAt req 0 == 0) := by
    rw [test,dx]
    simpa using zeroLength (off := 0) full (by decide)
  format_keep

theorem extendFirstIndex : Advance 0x402c93 := by
  format_start
  obtain ⟨ax,cx,_⟩ := facts
  format_pure F4011a0P06.row402c93 to 0x402c96 at j
  have mov : u.regValue .rcx = ((s.regValue .rcx).setWidth 16).setWidth 64 := eff.writes
  have result : u.regValue .rcx = word (lengthAt req 0) := by
    rw [mov,cx]
    apply BitVec.eq_of_toNat_eq
    have bound := lengthBound (off := 0) full (by decide)
    simp only [word,BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.reducePow]
    omega
  format_keep

theorem firstDataBase : Advance 0x402c96 := by
  format_start
  obtain ⟨ax,cx,_⟩ := facts
  format_pure F4011a0P06.row402c96 to 0x402c9d at j
  have base := (firstFormatStage inv src sel (by rw [pc]; decide)).rbx
  have lea : u.regValue .rdx = s.regValue .rbx + 0x308a := eff.writes
  have result : u.regValue .rdx = 0x4510ca := by rw [lea,base]; rfl
  format_keep

theorem firstLimitBase : Advance 0x402c9d := by
  format_start
  obtain ⟨ax,cx,dx,_⟩ := facts
  format_pure F4011a0P06.row402c9d to 0x402ca1 at j
  have base := (firstFormatStage inv src sel (by rw [pc]; decide)).rbx
  have lea : u.regValue .rsi = (AddrMode.sib 3 (some 1) 0 .none).addr (attemptState s i.bits) 0 := eff.writes
  have br : AddrMode.reg64 3 (attemptState s i.bits) = s.regValue .rbx := rfl
  have cr : AddrMode.reg64 1 (attemptState s i.bits) = s.regValue .rcx := rfl
  have result : u.regValue .rsi = word (0x44e040 + lengthAt req 0) := by
    rw [lea]
    simp only [AddrMode.addr, Disp.value, show (0 : BitVec 2).toNat = 0 by decide, BitVec.shiftLeft_zero,br,cr,base,cx]
    rw [show (0x44e040 + word (lengthAt req 0) + 0 : BitVec 64) = 0x44e040 + word (lengthAt req 0) from BitVec.add_zero _]
    exact BitVec.ofNat_add_ofNat _ _
  format_keep

theorem firstDataLimit : Advance 0x402ca1 := by
  format_start
  obtain ⟨ax,dx,si,_⟩ := facts
  format_pure F4011a0P06.row402ca1 to 0x402ca8 at j
  have add : u.regValue .rsi = s.regValue .rsi + 0x308a := eff.writes
  have result : u.regValue .rsi = word (0x4510ca + lengthAt req 0) := by
    rw [add,si]
    rw [show word (0x44e040 + lengthAt req 0) + 0x308a = word ((0x44e040 + lengthAt req 0)+0x308a) from BitVec.ofNat_add_ofNat _ _]
    exact congrArg word (by omega)
  format_keep

theorem clearFirstIndex : Advance 0x402ca8 := by
  format_start
  obtain ⟨ax,dx,si,_⟩ := facts
  format_pure F4011a0P06.row402ca8 to 0x402caa at j
  have xor : u.regValue .rcx = (((s.regValue .rcx).setWidth 32) ^^^ ((s.regValue .rcx).setWidth 32)).setWidth 64 := eff.writes
  have result : u.regValue .rcx = 0 := by rw [xor]; simp
  format_keep

theorem firstSpace : Advance 0x402caa := by
  format_start
  obtain ⟨ax,dx,si,cx,_⟩ := facts
  format_pure F4011a0P06.row402caa to 0x402caf at j
  have result : u.regValue .rdi = 32 := eff.writes
  format_keep

theorem firstLoopEntry : Advance 0x402caf := by
  format_start
  obtain ⟨ax,dx,si,di,cx,_⟩ := facts
  format_pure F4011a0P06.row402caf to 0x402cb0 at 0
  format_keep

end ProvableZdr.Gate.Proof.Sub.ChildSetup.Format
