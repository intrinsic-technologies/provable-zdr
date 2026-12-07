import ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderRules

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.Format
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs LinuxUserProofs LinuxUserProofs.Bridge Census

theorem secondStart : Advance 0x4032e1 := by
  format_start
  obtain ⟨ax,r13,_⟩ := facts
  format_pure F4011a0P08.row4032e1 to 0x4032e4 at j
  have inc : u.regValue .r13 = s.regValue .r13 + 1 := eff.writes
  have result : u.regValue .r13 = word (lengthAt req 0 + 1) := by
    rw [inc,r13]
    exact BitVec.ofNat_add_ofNat _ _
  format_keep

theorem loadSecondLength : Advance 0x4032e4 := by
  format_start
  obtain ⟨ax,r13,_⟩ := facts
  format_pure F4011a0P08.row4032e4 to 0x4032eb at j
  have result := formatLengthLoad inv src sel run old.input full (.inr pc)
  simp only [pc,show word 0x4032e4 ≠ 0x402c68 by decide,ite_false] at result
  format_keep

theorem copySecondLength : Advance 0x4032eb := by
  format_start
  obtain ⟨ax,r13,cx,_⟩ := facts
  format_pure F4011a0P08.row4032eb to 0x4032ed at j
  have mov : u.regValue .rdx = ((s.regValue .rcx).setWidth 32).setWidth 64 := eff.writes
  have result : u.regValue .rdx = (rawFieldLength req 512).setWidth 64 := by
    rw [mov,cx]
    simp
  format_keep

theorem rotateSecondLength : Advance 0x4032ed := by
  format_start
  obtain ⟨ax,r13,cx,dx,_⟩ := facts
  format_pure F4011a0P08.row4032ed to 0x4032f1 at j
  have rol : u.regValue .rdx = mergeGPR 16 (((s.regValue .rdx).setWidth 16).rotateLeft 8) (s.regValue .rdx) := eff.writes
  have result : u.regValue .rdx = (rotated req 512).setWidth 64 := by
    rw [rol,dx]
    simpa using mergeRot (rawFieldLength req 512)
  format_keep

theorem extendSecondLength : Advance 0x4032f1 := by
  format_start
  obtain ⟨ax,r13,cx,dx,_⟩ := facts
  format_pure F4011a0P08.row4032f1 to 0x4032f4 at j
  have mov : u.regValue .rsi = ((s.regValue .rdx).setWidth 16).setWidth 64 := eff.writes
  have result : u.regValue .rsi = (rotated req 512).setWidth 64 := by
    rw [mov,dx]
    simp
  format_keep

theorem compareSecondLength : Advance 0x4032f4 := by
  format_start
  obtain ⟨ax,r13,cx,dx,si,_⟩ := facts
  format_pure F4011a0P08.row4032f4 to 0x4032fa at j
  have cmp : carry u = decide (((s.regValue .rsi).setWidth 32).toNat < 510) := eff.flags.1
  have result : carry u = decide ((rotated req 512).toNat < 510) := by
    rw [cmp,si]
    simp only [BitVec.toNat_setWidth, Nat.reducePow]
    have := (rotated req 512).isLt
    rw [Nat.mod_eq_of_lt (by omega : (rotated req 512).toNat < 18446744073709551616),
      Nat.mod_eq_of_lt (by omega : (rotated req 512).toNat < 4294967296)]
  format_keep

theorem capSecondLength : Advance 0x4032fa := by
  format_start
  obtain ⟨ax,r13,cx,dx,cf,_⟩ := facts
  format_pure F4011a0P08.row4032fa to 0x4032fd at j
  have mov : u.regValue .rax = (if carry s then (s.regValue .rdx).setWidth 32
      else (s.regValue .rax).setWidth 32).setWidth 64 := eff.writes
  have result : u.regValue .rax = word (lengthAt req 512) := by
    rw [mov, cf, ax, dx, lengthAt, promptFieldLength (by omega)]
    simpa using capSelect (rotated req 512)
  format_keep

theorem testSecondLength : Advance 0x4032fd := by
  format_start
  obtain ⟨ax,r13,cx,_⟩ := facts
  format_pure F4011a0P08.row4032fd to 0x403300 at j
  have test : zero u = ((((s.regValue .rcx).setWidth 16) &&& ((s.regValue .rcx).setWidth 16)) == 0) := eff.flags.2.2.2.1
  have result : zero u = (lengthAt req 512 == 0) := by
    rw [test,cx]
    simpa using zeroLength (off := 512) full (by decide)
  format_keep

theorem extendSecondIndex : Advance 0x403302 := by
  format_start
  obtain ⟨ax,r13,_⟩ := facts
  format_pure F4011a0P08.row403302 to 0x403305 at j
  have mov : u.regValue .rax = ((s.regValue .rax).setWidth 16).setWidth 64 := eff.writes
  have result : u.regValue .rax = word (lengthAt req 512) := by
    rw [mov,ax]
    apply BitVec.eq_of_toNat_eq
    have bound := lengthBound (off := 512) full (by decide)
    simp only [word,BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.reducePow]
    omega
  format_keep

theorem clearSecondIndex : Advance 0x403305 := by
  format_start
  obtain ⟨ax,r13,_⟩ := facts
  format_pure F4011a0P08.row403305 to 0x403307 at j
  have xor : u.regValue .rcx = (((s.regValue .rcx).setWidth 32) ^^^ ((s.regValue .rcx).setWidth 32)).setWidth 64 := eff.writes
  have result : u.regValue .rcx = 0 := by rw [xor]; simp
  format_keep

theorem secondSpace : Advance 0x403307 := by
  format_start
  obtain ⟨ax,r13,cx,_⟩ := facts
  format_pure F4011a0P08.row403307 to 0x40330c at j
  have result : u.regValue .rdx = 32 := eff.writes
  format_keep

theorem secondLoopEntry : Advance 0x40330c := by
  format_start
  obtain ⟨ax,r13,cx,dx,_⟩ := facts
  format_pure F4011a0P08.row40330c to 0x403310 at 0
  format_keep

end ProvableZdr.Gate.Proof.Sub.ChildSetup.Format
