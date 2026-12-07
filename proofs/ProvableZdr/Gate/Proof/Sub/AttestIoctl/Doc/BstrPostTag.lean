import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.BstrPostCases
import ProvableZdr.Gate.Proof.Sub.Port.JumpExact

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Bstr
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive
open X86 X86Proofs X86.UserProcess X86.Helpers
open AttestEnc (AttestWord row_step_mem row_step_quiet gateByte_of_ext reg_of_gpr cmp_cf_eq
  cmp_zf_eq selected_of_tables attest_jcc8_step condHolds_2 condHolds_5 condHolds_7)

theorem s325 : Advance .p325 .p329 := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, bc, result⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, same⟩ := row_step_quiet F406310.row406325 m on pc step rfl
  have z : (fl y).ZF = (cmpSpec (memLoad x.external (x.regValue .rsp + 0) 8) 1).ZF := eff.flags.2.2.2.1
  rw [bc.1, show (0x4479a0 : BitVec 64) + 0 = 0x4479a0 by decide, cmp_zf_eq] at z
  refine ⟨tbl, eff.rip, kept% eff kp, base% eff bc same, ?_⟩
  rcases result with good | bad
  · have rd := load8 m on (A := 0x4479a0) rfl good.1 (by decide) (by decide)
    exact .inr ⟨good.same same, by rw [z, rd]; rfl⟩
  · have rd := load8 m on (A := 0x4479a0) rfl bad (by decide) (by decide)
    exact .inl ⟨(same _).trans bad, by rw [z, rd]; rfl⟩

theorem s329 : Fork .p329 .p332 .p32b := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, bc, branch⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨ext, gpr, taken, fall⟩ := attest_jcc8_step 5 0x07 m on
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step
  have table : KernelTables x y := by unfold KernelTables; rw [ext]
  have base := bc.same (reg_of_gpr gpr _) (reg_of_gpr gpr _) (reg_of_gpr gpr _) (gateByte_of_ext ext)
  refine ⟨table, ?_⟩
  rcases branch with ⟨_, zf⟩ | ⟨good, zf⟩
  · have rip := fall (by rw [AttestEnc.condHolds_5, show (StatusFlags.ofRFLAGS x.RFLAGS).ZF = true from zf]; rfl)
    exact .inr ⟨by rw [rip,pc]; rfl, kp.of_gpr gpr, base⟩
  · have rip := taken (by rw [AttestEnc.condHolds_5, show (StatusFlags.ofRFLAGS x.RFLAGS).ZF = false from zf]; rfl)
    exact .inl ⟨by rw [rip,pc]; rfl, kp.of_gpr gpr, base, good.same (gateByte_of_ext ext)⟩

theorem s32b : Advance .p32b .p330 := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, bc⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, same⟩ := row_step_quiet F406310.row40632b m on pc step rfl
  exact ⟨tbl, eff.rip, kept% eff kp, base% eff bc same⟩

theorem s330 : Advance .p330 .p34e := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, bc⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨_, ext, gpr, jump⟩ := Proof.CallSetup.JumpForm.step_exact (.jmp8 0x1c) m on
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step
  have rip : y.RIP = (JumpForm.jmp8 0x1c).target x.RIP := jump
  have table : KernelTables x y := by unfold KernelTables; rw [ext]
  have base := bc.same (reg_of_gpr gpr _) (reg_of_gpr gpr _) (reg_of_gpr gpr _) (gateByte_of_ext ext)
  exact ⟨table, by rw [rip,pc]; rfl, kp.of_gpr gpr, base⟩

theorem s332 : Advance .p332 .p334 := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, bc, good⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, same⟩ := row_step_quiet F406310.row406332 m on pc step rfl
  exact ⟨tbl, eff.rip, kept% eff kp, base% eff bc same, good.same same⟩

theorem s334 : Advance .p334 .p339 := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, bc, tag, byte, found, major⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, same⟩ := row_step_quiet F406310.row406334 m on pc step rfl
  have z : (fl y).ZF = (cmpSpec (memLoad x.external (x.regValue .rsp + 8) 8) 2).ZF := eff.flags.2.2.2.1
  have rd := load8 m on (A := 0x4479a0 + 8) rfl found (by decide) (by decide)
  rw [bc.1, cmp_zf_eq, rd] at z
  refine ⟨tbl, eff.rip, kept% eff kp, base% eff bc same, fun zz => ?_⟩
  rw [z, decide_eq_true_eq] at zz
  have two : byte.toNat = 2 := zz
  obtain ⟨v, p, val, dec, hd⟩ := major two
  exact ⟨v, p, AttestWord.same same val, dec.same same, hd⟩

theorem s339 : Fork .p339 .p34e .p33b := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, bc, major⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨ext, gpr, taken, fall⟩ := attest_jcc8_step 5 0x13 m on
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step
  have table : KernelTables x y := by unfold KernelTables; rw [ext]
  have base := bc.same (reg_of_gpr gpr _) (reg_of_gpr gpr _) (reg_of_gpr gpr _) (gateByte_of_ext ext)
  refine ⟨table, ?_⟩
  cases zf : (fl x).ZF with
  | false =>
    have rip := taken (by rw [AttestEnc.condHolds_5, show (StatusFlags.ofRFLAGS x.RFLAGS).ZF = false from zf]; rfl)
    exact .inl ⟨by rw [rip,pc]; rfl, kp.of_gpr gpr, base⟩
  | true =>
    have rip := fall (by rw [AttestEnc.condHolds_5, show (StatusFlags.ofRFLAGS x.RFLAGS).ZF = true from zf]; rfl)
    obtain ⟨v, p, val, dec, hd⟩ := major zf
    exact .inr ⟨by rw [rip,pc]; rfl, kp.of_gpr gpr, base, v, p,
      AttestWord.same (gateByte_of_ext ext) val, dec.same (gateByte_of_ext ext), hd⟩

theorem s33b : Advance .p33b .p340 := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, bc, v, p, val, dec, hd⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, same⟩ := row_step_quiet F406310.row40633b m on pc step rfl
  have w : y.regValue .rax = memLoad x.external (x.regValue .rsp + 16) 64 := eff.writes
  rw [bc.1] at w
  have read := load64 m on (A := 0x4479a0 + 16) rfl val (by decide) (by decide)
  exact ⟨tbl, eff.rip, kept% eff kp, base% eff bc same, v, p, ⟨dec.same same, hd⟩, w.trans read⟩

theorem s340 : Advance .p340 .p346 := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, bc, v, p, ⟨dec, hd⟩, ax⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, same⟩ := row_step_quiet F406310.row406340 m on pc step rfl
  have c : (fl y).CF = (cmpSpec (x.regValue .rax) 0x3000).CF := eff.flags.1
  have z : (fl y).ZF = (cmpSpec (x.regValue .rax) 0x3000).ZF := eff.flags.2.2.2.1
  have val : (x.regValue .rax).toNat = v := by rw [ax]; exact ofNat_toNat' (cborHead_bounds hd).2.2
  rw [cmp_cf_eq, val] at c
  rw [cmp_zf_eq, val] at z
  refine ⟨tbl, eff.rip, kept% eff kp, base% eff bc same, v, p, ⟨dec.same same, hd⟩,
    (show y.regValue .rax = x.regValue .rax from reg% eff 0).trans ax, ?_⟩
  rw [condHolds_6, c, z]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  change (v < 12288 ∨ v = 12288) ↔ v ≤ 12288
  omega

theorem s346 : Fork .p346 .p360 .p348 := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, bc, v, p, ⟨dec, hd⟩, ax, iff⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨ext, gpr, taken, fall⟩ := attest_jcc8_step 6 0x18 m on
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step
  have table : KernelTables x y := by unfold KernelTables; rw [ext]
  have base := bc.same (reg_of_gpr gpr _) (reg_of_gpr gpr _) (reg_of_gpr gpr _) (gateByte_of_ext ext)
  refine ⟨table, ?_⟩
  cases c : condHolds 6 (fl x) with
  | true =>
    exact .inl ⟨by rw [taken c,pc]; rfl, kp.of_gpr gpr, v, p, base,
      ⟨dec.same (gateByte_of_ext ext), hd⟩, (reg_of_gpr gpr _).trans ax, iff.mp c⟩
  | false => exact .inr ⟨by rw [fall c,pc]; rfl, kp.of_gpr gpr, base⟩

theorem s34c : Advance .p34c .p351 := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, bc⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨_, ext, gpr, jump⟩ := Proof.CallSetup.JumpForm.step_exact (.jmp8 0x03) m on
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step
  have rip : y.RIP = (JumpForm.jmp8 0x03).target x.RIP := jump
  have table : KernelTables x y := by unfold KernelTables; rw [ext]
  have base := bc.same (reg_of_gpr gpr _) (reg_of_gpr gpr _) (reg_of_gpr gpr _) (gateByte_of_ext ext)
  exact ⟨table, by rw [rip,pc]; rfl, kp.of_gpr gpr, base⟩

theorem s377 : Advance .p377 .p351 := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, bc⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨_, ext, gpr, jump⟩ := Proof.CallSetup.JumpForm.step_exact (.jmp8 0xd8) m on
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step
  have rip : y.RIP = (JumpForm.jmp8 0xd8).target x.RIP := jump
  have table : KernelTables x y := by unfold KernelTables; rw [ext]
  have base := bc.same (reg_of_gpr gpr _) (reg_of_gpr gpr _) (reg_of_gpr gpr _) (gateByte_of_ext ext)
  exact ⟨table, by rw [rip,pc]; rfl, kp.of_gpr gpr, base⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Bstr
