import P256.Proofs.PublicKeyWrapper.Compute.Tag.Low
import P256.Proofs.PublicKeyWrapper.Compute.Tag.Words.Second
import P256.Proofs.PublicKeyWrapper.Compute.Tag.Words.Third
import P256.Proofs.PublicKeyWrapper.Compute.Tag.Words.High
import P256.Proofs.PublicKeyWrapper.Compute.Tag.Words.Validity
import P256.Proofs.SecretKeyFromBytes.Compare

set_option autoImplicit false

open P256.Proofs.SecretKeyFromBytes.Scalar

namespace P256.Proofs.PublicKeyWrapper.Compute.Tag

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem compare_correct_exact [Bindings] {s : RamState} {boundary : ReturnBoundary}
    (hout : ¬ InProgram boundary.rip) (ready : ReadyToStep s) (loaded : ProgramLoaded s)
    (pre : BorrowSlotPre 0x101e54 s) :
    ∃ t, Advances boundary 42 s t ∧ ReadyToStep t ∧ ProgramLoaded t ∧
      BorrowSlotPre 0x101ef3 t ∧ AgreesExcept (compareFrame s) s t ∧
      t.regValue .rdi = if (compareInput s).toNat < P256.Spec.Operations.domain.n then 1 else 0 := by
  obtain ⟨t0, run0, rd0, ld0, p0, f0, zero0, low0⟩ := low_correct_exact hout ready loaded pre
  obtain ⟨t1, run1, rd1, ld1, p1, h1, f1⟩ :=
    compare_run_counted (s := t0) (q := 0x101e9e) (offset := 0x1e81)
      (second_word_correct_checked boundary hout _ (_root_.Crypto.BlockRow.ignore publicSecondRows).checked) (by decide +kernel) (by decide +kernel)
      rd0 ld0 p0 p0.rip rfl
      (by simp [secondWordEffect, Effect.components, compareFrame])
  have g1 := compare_trans f0 f1
  obtain ⟨t2, run2, rd2, ld2, p2, h2, f2⟩ :=
    compare_run_counted (s := t1) (q := 0x101ebd) (offset := 0x1e9e)
      (third_word_correct_checked boundary hout _ (_root_.Crypto.BlockRow.ignore publicThirdRows).checked) (by decide +kernel) (by decide +kernel)
      rd1 ld1 p1 p1 rfl
      (by simp [thirdWordEffect, Effect.components, compareFrame])
  have g2 := compare_trans g1 f2
  obtain ⟨t3, run3, rd3, ld3, p3, h3, f3⟩ :=
    compare_run_counted (s := t2) (q := 0x101ee6) (offset := 0x1ebd)
      (high_word_correct_checked boundary hout _ (_root_.Crypto.BlockRow.ignore publicHighRows).checked) (by decide +kernel) (by decide +kernel)
      rd2 ld2 p2 p2 rfl
      (by simp [highWordEffect, Effect.components, compareFrame])
  have g3 := compare_trans g2 f3
  obtain ⟨t4, run4, rd4, ld4, p4, h4, f4⟩ :=
    compare_run_counted (s := t3) (q := 0x101ef3) (offset := 0x1ee6)
      (validity_correct_checked boundary hout _ (_root_.Crypto.BlockRow.ignore publicValidityRows).checked) (by decide +kernel) (by decide +kernel)
      rd3 ld3 p3 p3 rfl
      (by simp [validityEffect, Effect.components, compareFrame])
  have x1 : t0.regValue .r12 = s.regValue .r12 :=
    f0.read (n := 64) (r := 12) (by simp [compareFrame])
  have x2 : t1.regValue .r13 = s.regValue .r13 :=
    g1.read (n := 64) (r := 13) (by simp [compareFrame])
  have x3 : t2.regValue .rbp = s.regValue .rbp :=
    g2.read (n := 64) (r := 5) (by simp [compareFrame])
  have zero2 : t2.regValue .rcx = 0 :=
    ((h1.agrees.trans h2.agrees).read (n := 64) (r := 1)
      (by simp [secondWordEffect, thirdWordEffect, Effect.components])).trans zero0
  have w1 := h1.writes.2
  change t1.regValue .rdx = (~~~t0.regValue .r12 |||
    (0x4319055258e8617c + t0.regValue .r12 + t0.regValue .rdx)) >>> 63 at w1
  rw [x1, low0] at w1
  have w2 := h2.writes.2.2
  change t2.regValue .rsi = (~~~t1.regValue .r13 |||
    (((t1.regValue .rdx - 1) >>> 63) + t1.regValue .r13)) >>> 63 at w2
  rw [x2, w1] at w2
  have w3 := h3.writes.2.2.2
  change t3.regValue .rsi = (0x100000000 + t2.regValue .rbp +
    (t2.regValue .rcx - t2.regValue .rsi).sshiftRight 63 ||| ~~~t2.regValue .rbp) >>> 63 at w3
  have zero_sub (x : BitVec 64) : (0 : BitVec 64) - x = -x := BitVec.zero_sub x
  rw [x3, zero2, w2, zero_sub] at w3
  have wb : t3.regValue .rsi = orderBorrow (compareInput s) := by
    simpa only [orderBorrow, compareInput, BitVec.or_comm] using w3
  have w4 := h4.writes.2.2
  change t4.regValue .rdi = ((t3.regValue .rsi).setWidth 8 &&& 1).setWidth 64 at w4
  rw [wb, orderBorrow_validity] at w4
  exact ⟨t4, (((run0.trans run1).trans run2).trans run3).trans run4,
    rd4, ld4, p4, compare_trans g3 f4, w4⟩

end P256.Proofs.PublicKeyWrapper.Compute.Tag
