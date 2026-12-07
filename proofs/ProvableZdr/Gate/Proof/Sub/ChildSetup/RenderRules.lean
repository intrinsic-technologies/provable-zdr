import ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderState

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.Format
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs LinuxUserProofs LinuxUserProofs.Bridge Census

theorem unchangedReg {effect : X86Proofs.Effect} {s u : KernelState} (eff : effect.Holds s u) (r : Syntax.Reg)
    (free : Component.reg (BitVec.ofNat 5 r.fin.val) ∉ effect.components) :
    u.regValue r = s.regValue r := by
  cases r <;> exact eff.agrees.agree _ free rfl

theorem capSelect (x : BitVec 16) :
    (if decide (x.toNat < 510) then x.setWidth 32 else (510 : BitVec 32)).setWidth 64 =
      word (min 510 x.toNat) := by
  by_cases small : x.toNat < 510
  · simp only [small,decide_true,ite_true,Nat.min_eq_right (by omega : x.toNat ≤ 510)]
    exact BitVec.eq_of_toNat_eq (by have := x.isLt; simp [word, BitVec.toNat_setWidth])
  · simp only [small,decide_false,Nat.min_eq_left (Nat.le_of_not_gt small)]
    rfl

theorem zeroLength {req : ByteArray} {off} (full : req.size = 1024) (at_ : off = 0 ∨ off = 512) :
    (rawFieldLength req off == 0) = (lengthAt req off == 0) := by
  rw [lengthAt, promptFieldLength (by omega)]
  generalize rawFieldLength req off = x
  have eq : x.rotateLeft 8 = 0 ↔ x = 0 := by
    constructor
    · intro h
      have hn := congrArg BitVec.toNat h
      change (x.rotateLeft 8).toNat = 0 at hn
      simp only [BitVec.toNat_rotateLeft, Nat.reduceMod, Nat.reduceSub, Nat.reducePow,
        Nat.or_eq_zero_iff, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] at hn
      apply BitVec.eq_of_toNat_eq
      change x.toNat = 0
      have small : x.toNat < 256 := by omega
      have low : x.toNat * 256 < 65536 := by omega
      rw [Nat.mod_eq_of_lt low] at hn
      omega
    · rintro rfl; decide
  by_cases z : x = 0
  · subst x; decide
  · have nz : (x.rotateLeft 8).toNat ≠ 0 := by
      intro hn; exact z (eq.mp (BitVec.eq_of_toNat_eq hn))
    rw [beq_eq_false_iff_ne.mpr z, beq_eq_false_iff_ne.mpr (by omega : min 510 (x.rotateLeft 8).toNat ≠ 0)]

theorem mergeRot (x : BitVec 16) :
    mergeGPR 16 (x.rotateLeft 8) (x.setWidth 64) = (x.rotateLeft 8).setWidth 64 := by
  generalize x.rotateLeft 8 = y
  have small := x.isLt
  have div : x.toNat / 65536 = 0 := by omega
  simp [mergeGPR, X86.Runtime.setSlice, BitVec.toNat_setWidth_of_le (by decide : 16 ≤ 64),
    Nat.shiftRight_eq_div_pow, div, Nat.mod_one]

set_option hygiene false in
macro "format_start" : tactic => `(tactic|
  (intro h s w i u es req j inv src sel pc run full old
   have guard := old.guard
   have facts := old.cpu
   simp only [point, satisfies] at facts guard))

set_option hygiene false in
macro "format_pure " row:term " to " dst:num " at " idx:term : tactic => `(tactic|
  (obtain ⟨_, eff, quiet⟩ := AttestEnc.fast_step_quiet $row inv.endpoint.refined.machine sel pc run rfl
   have dest : u.RIP = word $dst := eff.rip
   rw [dest]
   change ∃ k, Holds $dst req k u
   refine ⟨$idx, old.move quiet ?_ ?_ ?_⟩
   · first | rfl | (simp only [point]; omega)
   · first | trivial | exact guard | (simp only [point]; omega)
   simp only [point, satisfies]))

set_option hygiene false in
macro "format_keep" : tactic => `(tactic|
  (repeat' apply And.intro
   all_goals first
     | trivial
     | assumption
     | (refine (unchangedReg eff _ (of_decide_eq_true rfl)).trans ?_; assumption)
     | (have flags : StatusFlags.ofRFLAGS u.RFLAGS = StatusFlags.ofRFLAGS s.RFLAGS := eff.agrees.agree .flags (of_decide_eq_true rfl) rfl
        first | (unfold carry; rw [flags]; assumption) | (unfold zero; rw [flags]; assumption))))

end ProvableZdr.Gate.Proof.Sub.ChildSetup.Format
