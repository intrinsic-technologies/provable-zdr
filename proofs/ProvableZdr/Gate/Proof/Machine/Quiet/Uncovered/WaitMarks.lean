import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.WaitRoutes
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotClause
import ProvableZdr.Gate.Census.Rows.F400014
import ProvableZdr.Gate.Census.Rows.F400980P1
import ProvableZdr.Gate.Census.Rows.F4011a0P10
import ProvableZdr.Gate.Census.Rows.F4011a0P18

namespace ProvableZdr.Gate.Proof.QuietRest.WaitAfter
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs Census CallSetup Sub.Kept

/-- Register and flag facts needed at the three conditional exits from the spans. -/
inductive Mark where
  | free | differentPid | waitFlag | errorRax | errorR11 | errorFlag
  deriving DecidableEq

def mark (pc : Nat) (chain : List Nat) : Mark :=
  if pc == 0x40389a || (pc == 0x400272 && chain.head? == some 0x403895) then .differentPid
  else if pc == 0x40389d then .waitFlag
  else if (0x4057e4 ≤ pc && pc ≤ 0x4057f5) || (0x400025 ≤ pc && pc ≤ 0x40002a) ||
    pc == 0x400046 || (0x400dc3 ≤ pc && pc ≤ 0x400e1a) || pc == 0x400ea2 then .errorRax
  else if (0x40002d ≤ pc && pc ≤ 0x400043) ||
    (0x400047 ≤ pc && pc ≤ 0x400082 && chain.head? == some 0x40003e) then .errorR11
  else if pc == 0x400e1d || pc == 0x400ea5 then .errorFlag
  else .free

def Mark.holds (ctx : ThreadContext) : Mark → Prop
  | .free => True
  | .differentPid => ctx.get .rax ≠ ctx.get .r13
  | .waitFlag => (StatusFlags.ofRFLAGS ctx.RFLAGS).ZF = false
  | .errorRax => ctx.get .rax = -1
  | .errorR11 => ctx.get .r11 = -1
  | .errorFlag => (StatusFlags.ofRFLAGS ctx.RFLAGS).SF = true

private def preserves (pc : Nat) (r : Syntax.Reg) : Bool :=
  (regsAt pc).any fun writes => !writes.contains r

def transfers (pc : Nat) (a : Mark) : Mark → Bool
  | .free => true
  | .differentPid => a == .differentPid && preserves pc .rax && preserves pc .r13
  | .waitFlag => pc == 0x40389a && a == .differentPid
  | .errorRax => pc == 0x4057dd || (pc == 0x400043 && a == .errorR11) ||
      (a == .errorRax && preserves pc .rax)
  | .errorR11 => (pc == 0x40002a && a == .errorRax) || (a == .errorR11 && preserves pc .r11)
  | .errorFlag => (pc == 0x400e1a || pc == 0x400ea2) && a == .errorRax

private theorem sameReg {h s w i u es r} (inv : Invariant installed h s w) (sel : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (ok : preserves s.RIP.toNat r) :
    u.regValue r = s.regValue r := by
  cases hit : regsAt s.RIP.toNat with
  | none => simp [preserves, hit] at ok
  | some wr =>
    exact regSpec_of_regsAt hit inv sel rfl step r (by simpa [preserves,hit] using ok)

/-- The decoded compare, register moves and TESTs establish the new marks.
The register census discharges every intervening preservation step. -/
theorem transfers_sound {h s w i u es a b} (inv : Invariant installed h s w) (sel : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (old : a.holds (ThreadContext.capture s))
    (ok : transfers s.RIP.toNat a b) : b.holds (ThreadContext.capture u) := by
  have m := inv.endpoint.refined.machine
  cases b with
  | free => trivial
  | differentPid =>
    simp only [transfers, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨rfl,k1⟩,k2⟩ := ok
    change u.regValue .rax ≠ u.regValue .r13
    rwa [sameReg inv sel step k1, sameReg inv sel step k2]
  | waitFlag =>
    simp only [transfers, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨pc,rfl⟩ := ok
    have ip : s.RIP = 0x40389a := BitVec.eq_of_toNat_eq pc
    have z : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec (s.regValue .rax) (s.regValue .r13)).ZF :=
      (F4011a0P10.row40389a.step m sel ip step).1.flags.2.2.2.1
    rw [cmpSpec_ZF] at z
    exact z.trans (beq_eq_false_iff_ne.mpr old)
  | errorRax =>
    simp only [transfers, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
    rcases ok with (pc | ⟨pc,rfl⟩) | ⟨rfl,k⟩
    · have ip : s.RIP = 0x4057dd := BitVec.eq_of_toNat_eq pc
      exact (F4011a0P18.row4057dd.step m sel ip step).1.writes
    · have ip : s.RIP = 0x400043 := BitVec.eq_of_toNat_eq pc
      have mv : u.regValue .rax = s.regValue .r11 := (F400014.row400043.step m sel ip step).1.writes
      exact mv.trans old
    · exact (sameReg inv sel step k).trans old
  | errorR11 =>
    simp only [transfers, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
    rcases ok with ⟨pc,rfl⟩ | ⟨rfl,k⟩
    · have ip : s.RIP = 0x40002a := BitVec.eq_of_toNat_eq pc
      have mv : u.regValue .r11 = s.regValue .rax := (F400014.row40002a.step m sel ip step).1.writes
      exact mv.trans old
    · exact (sameReg inv sel step k).trans old
  | errorFlag =>
    simp only [transfers, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨pc,rfl⟩ := ok
    have hrax : s.regValue .rax = -1 := old
    have sign : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rax &&& s.regValue .rax).msb := by
      rcases pc with p | p
      · have ip : s.RIP = 0x400e1a := BitVec.eq_of_toNat_eq p
        exact (F400980P1.row400e1a.step m sel ip step).1.flags.2.2.2.2.1
      · have ip : s.RIP = 0x400ea2 := BitVec.eq_of_toNat_eq p
        exact (F400980P1.row400ea2.step m sel ip step).1.flags.2.2.2.2.1
    rw [hrax] at sign
    exact sign


/-- Each exceptional successor is the fall-through of a branch whose saved
comparison or sign flag selects the other arm. -/
theorem branch_excluded {h s w i u es chain} (inv : Invariant installed h s w)
    (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (old : (mark s.RIP.toNat chain).holds (ThreadContext.capture s)) :
    (s.RIP.toNat, u.RIP.toNat) ∉ branches := by
  intro exit_
  simp only [branches, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at exit_
  rcases exit_ with ⟨from_,to_⟩ | ⟨from_,to_⟩ | ⟨from_,to_⟩
  · have ip : s.RIP = 0x40389d := BitVec.eq_of_toNat_eq from_
    rw [from_] at old
    have flag : (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false := old
    obtain ⟨_,_,_,rip⟩ := Sub.MTruncate.jcc32_exec (p := 0x40389d) (cc := 5) (d := 0x1f30)
      (T := 0x4057d3) (F := 0x4038a3) inv.endpoint.refined.machine sel ip
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) step
    rw [condHolds_5, flag] at rip
    rw [rip] at to_
    contradiction
  · have ip : s.RIP = 0x400e1d := BitVec.eq_of_toNat_eq from_
    rw [from_] at old
    have flag : (StatusFlags.ofRFLAGS s.RFLAGS).SF = true := old
    obtain ⟨_,_,_,rip⟩ := Sub.MTruncate.jcc32_exec (p := 0x400e1d) (cc := 8) (d := 0x328)
      (T := 0x40114b) (F := 0x400e23) inv.endpoint.refined.machine sel ip
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) step
    rw [condHolds_8, flag] at rip
    rw [rip] at to_
    contradiction
  · have ip : s.RIP = 0x400ea5 := BitVec.eq_of_toNat_eq from_
    rw [from_] at old
    have flag : (StatusFlags.ofRFLAGS s.RFLAGS).SF = true := old
    obtain ⟨_,_,_,rip⟩ := Sub.MTruncate.jcc32_exec (p := 0x400ea5) (cc := 8) (d := 0x15a)
      (T := 0x401005) (F := 0x400eab) inv.endpoint.refined.machine sel ip
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) step
    rw [condHolds_8, flag] at rip
    rw [rip] at to_
    contradiction

end ProvableZdr.Gate.Proof.QuietRest.WaitAfter
