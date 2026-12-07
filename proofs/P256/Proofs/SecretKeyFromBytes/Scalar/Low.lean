import P256.Proofs.SecretKeyFromBytes.Scalar.LowWord

set_option autoImplicit false

open P256.Proofs.SecretKeyFromBytes.Scalar (BorrowSlotPre)

namespace P256.Proofs.SecretKeyFromBytes.Scalar

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem low_correct_exact [Bindings] {s : RamState} {boundary : ReturnBoundary}
    (hout : ¬ InProgram boundary.rip) (ready : ReadyToStep s) (loaded : ProgramLoaded s)
    (pre : BorrowSlotPre 0x101b01 s) :
    ∃ t, Advances boundary 12 s t ∧ ReadyToStep t ∧ ProgramLoaded t ∧
      BorrowSlotPre 0x101b2e t ∧ AgreesExcept (compareFrame s) s t ∧
      t.regValue .rcx = 0 ∧
      t.regValue .rdx = (-((~~~(s.regValue .r15) |||
        (0x0c46353d039cdaaf + s.regValue .r15)) >>> 63)).sshiftRight 63 := by
  obtain ⟨t0, run0, rd0, ld0, p0, h0, f0⟩ :=
    compare_run_counted (s := s) (q := 0x101b1b) (offset := 0x1b01)
      (low_word_correct_checked boundary hout _ (_root_.Crypto.BlockRow.ignore lowWordRows).checked) (by decide +kernel) (by decide +kernel)
      ready loaded pre pre.rip rfl
      (by simp [lowWordEffect, Effect.components, compareFrame])
  obtain ⟨t1, run1, rd1, ld1, p1, h1, f1⟩ :=
    compare_run_counted (s := t0) (q := 0x101b2e) (offset := 0x1b1b)
      (borrow_setup_correct_checked boundary hout _ (_root_.Crypto.BlockRow.ignore borrowRows).checked) (by decide +kernel) (by decide +kernel)
      rd0 ld0 p0 p0 rfl
      (by simp [borrowSetupEffect, Effect.components, compareFrame])
  refine ⟨t1, run0.trans run1, rd1, ld1, p1, compare_trans f0 f1,
    h1.writes.2.2.1, ?_⟩
  have h := h1.writes.2.2.2
  change t1.regValue .rdx = (-t0.regValue .rcx).sshiftRight 63 at h
  exact h.trans (congrArg (fun x : BitVec 64 => (-x).sshiftRight 63) h0.writes.2)

end P256.Proofs.SecretKeyFromBytes.Scalar
