import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.BstrPostCases

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Bstr
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Receive
open X86 X86Proofs X86.UserProcess X86.Helpers
open AttestEnc (AttestWord row_step_mem row_step_quiet gateByte_of_ext reg_of_gpr cmp_cf_eq
  cmp_zf_eq selected_of_tables attest_jcc8_step condHolds_2 condHolds_5 condHolds_7)

private theorem Mid.at_jump {E : Env} {x y : KernelState} {v p : Nat} (md : Mid E x v p)
    (gpr : y.GPR = x.GPR) (ext : y.external = x.external) : Mid E y v p :=
  md.same (reg_of_gpr gpr _) (reg_of_gpr gpr _) (reg_of_gpr gpr _) (reg_of_gpr gpr _) (gateByte_of_ext ext)

theorem s360 : Advance .p360 .p364 := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, v, p, md⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, same⟩ := row_step_quiet F406310.row406360 m on pc step rfl
  have atD := toNat_lit_add (k := 8) md.1.2.2.1 (by have := ok.dHi; omega)
  have read := load64 m on atD md.2.1.1.2.1 (by have := ok.dLo; omega) (by have := ok.dHi; omega)
  have w : y.regValue .rdx = memLoad x.external (x.regValue .r14 + 8) 64 := eff.writes
  exact ⟨tbl, eff.rip, kept% eff kp, v, p, mid% eff md same, w.trans read⟩

theorem s364 : Advance .p364 .p368 := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, v, p, md, dx⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, same⟩ := row_step_quiet F406310.row406364 m on pc step rfl
  have atD := toNat_lit_add (k := 16) md.1.2.2.1 (by have := ok.dHi; omega)
  have read := load64 m on atD md.2.1.1.2.2.1 (by have := ok.dLo; omega) (by have := ok.dHi; omega)
  have w : y.regValue .rdi = memLoad x.external (x.regValue .r14 + 16) 64 := eff.writes
  exact ⟨tbl, eff.rip, kept% eff kp, v, p, mid% eff md same, (show y.regValue .rdx = x.regValue .rdx from reg% eff 2).trans dx, w.trans read⟩

theorem s368 : Advance .p368 .p36b := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, v, p, md, dx, di⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, same⟩ := row_step_quiet F406310.row406368 m on pc step rfl
  have w : y.regValue .rcx = x.regValue .rdx := eff.writes
  exact ⟨tbl, eff.rip, kept% eff kp, v, p, mid% eff md same, (show y.regValue .rdx = x.regValue .rdx from reg% eff 2).trans dx, (show y.regValue .rdi = x.regValue .rdi from reg% eff 7).trans di, w.trans dx⟩

theorem s36b : Advance .p36b .p36e := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, v, p, md, dx, di, cx⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, same⟩ := row_step_quiet F406310.row40636b m on pc step rfl
  have w : y.regValue .rcx = x.regValue .rcx - x.regValue .rdi := eff.writes
  have fit := (cborHead_bounds md.2.1.2).2.1
  rw [cx, di, ofNat_sub' fit (by have := ok.bHi; omega)] at w
  exact ⟨tbl, eff.rip, kept% eff kp, v, p, mid% eff md same, (show y.regValue .rdx = x.regValue .rdx from reg% eff 2).trans dx, (show y.regValue .rdi = x.regValue .rdi from reg% eff 7).trans di, w⟩

theorem s36e : Advance .p36e .p371 := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, v, p, md, dx, di, cx⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, same⟩ := row_step_quiet F406310.row40636e m on pc step rfl
  have c : (fl y).CF = (cmpSpec (x.regValue .rax) (x.regValue .rcx)).CF := eff.flags.1
  have z : (fl y).ZF = (cmpSpec (x.regValue .rax) (x.regValue .rcx)).ZF := eff.flags.2.2.2.1
  have ⟨_, fit, small⟩ := cborHead_bounds md.2.1.2
  have hval : (x.regValue .rax).toNat = v := by rw [md.2.2.1]; exact ofNat_toNat' small
  have hspace : (x.regValue .rcx).toNat = E.raw.size - p := by rw [cx]; exact ofNat_toNat' (by have := ok.bHi; omega)
  rw [cmp_cf_eq, hval, hspace] at c
  rw [cmp_zf_eq, hval, hspace] at z
  refine ⟨tbl, eff.rip, kept% eff kp, v, p, mid% eff md same, (show y.regValue .rdx = x.regValue .rdx from reg% eff 2).trans dx, (show y.regValue .rdi = x.regValue .rdi from reg% eff 7).trans di, ?_⟩
  rw [condHolds_6, c, z]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem s371 : Fork .p371 .p379 .p373 := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, v, p, md, dx, di, branch⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨ext, gpr, taken, fall⟩ := attest_jcc8_step 6 0x06 m on
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step
  have tbl : KernelTables x y := by unfold KernelTables; rw [ext]
  have md' := md.at_jump gpr ext
  refine ⟨tbl, ?_⟩
  cases c : condHolds 6 (fl x) with
  | true =>
    exact .inl ⟨by rw [taken c, pc]; rfl, kp.of_gpr gpr, v, p, md',
      (reg_of_gpr gpr _).trans dx, (reg_of_gpr gpr _).trans di, branch.mp c⟩
  | false => exact .inr ⟨by rw [fall c, pc]; rfl, kp.of_gpr gpr, md'.1⟩

theorem s379 : Advance .p379 .p37c := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, v, p, md, dx, di, fits⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, same⟩ := row_step_quiet F406310.row406379 m on pc step rfl
  have w : y.regValue .rsi = x.regValue .rdi := eff.writes
  exact ⟨tbl, eff.rip, kept% eff kp, v, p, mid% eff md same, (show y.regValue .rdx = x.regValue .rdx from reg% eff 2).trans dx, (show y.regValue .rdi = x.regValue .rdi from reg% eff 7).trans di, fits, w.trans di⟩

theorem s37c : Advance .p37c .p37f := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, v, p, md, dx, di, fits, si⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, same⟩ := row_step_quiet F406310.row40637c m on pc step rfl
  have w : y.regValue .rsi = x.regValue .rsi + x.regValue .rax := eff.writes
  have c : (fl y).CF = (addSpec (x.regValue .rsi) (x.regValue .rax)).2.CF := eff.flags.1
  have room : p + v < 2 ^ 64 := by have := ok.bHi; omega
  rw [si, md.2.2.1, ofNat_add'] at w
  have sum : (x.regValue .rsi).toNat + (x.regValue .rax).toNat < 2 ^ 64 := by
    rw [si, md.2.2.1, ofNat_toNat' (by omega : p < 2 ^ 64), ofNat_toNat' (by omega : v < 2 ^ 64)]
    exact room
  exact ⟨tbl, eff.rip, kept% eff kp, v, p, mid% eff md same, (show y.regValue .rdx = x.regValue .rdx from reg% eff 2).trans dx, (show y.regValue .rdi = x.regValue .rdi from reg% eff 7).trans di, fits, w, c.trans (add_cf_false sum)⟩

theorem s37f : Advance .p37f .p381 := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, v, p, md, dx, di, fits, si, cf⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨ext, gpr, taken, fall⟩ := attest_jcc8_step 2 0x1b m on
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step
  have tbl : KernelTables x y := by unfold KernelTables; rw [ext]
  have c : condHolds 2 (fl x) = false := by rw [AttestEnc.condHolds_2]; exact cf
  exact ⟨tbl, by rw [fall c, pc]; rfl, kp.of_gpr gpr, v, p, md.at_jump gpr ext,
    (reg_of_gpr gpr _).trans dx, (reg_of_gpr gpr _).trans di, fits, (reg_of_gpr gpr _).trans si⟩

theorem s381 : Advance .p381 .p384 := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, v, p, md, dx, di, fits, si⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, same⟩ := row_step_quiet F406310.row406381 m on pc step rfl
  have c : (fl y).CF = (cmpSpec (x.regValue .rsi) (x.regValue .rdx)).CF := eff.flags.1
  have z : (fl y).ZF = (cmpSpec (x.regValue .rsi) (x.regValue .rdx)).ZF := eff.flags.2.2.2.1
  have len : (x.regValue .rdx).toNat = E.raw.size := by rw [dx]; exact ofNat_toNat' (by have := ok.bHi; omega)
  have pos : (x.regValue .rsi).toNat = p + v := by rw [si]; exact ofNat_toNat' (by have := ok.bHi; omega)
  rw [cmp_cf_eq, pos, len] at c
  rw [cmp_zf_eq, pos, len] at z
  refine ⟨tbl, eff.rip, kept% eff kp, v, p, mid% eff md same, (show y.regValue .rdi = x.regValue .rdi from reg% eff 7).trans di, fits, (show y.regValue .rsi = x.regValue .rsi from reg% eff 6).trans si, ?_⟩
  rw [AttestEnc.condHolds_7, c, z]
  by_cases less : p + v < E.raw.size
  · simp [less]
  · have eq : p + v = E.raw.size := by omega
    simp [eq]

theorem s384 : Advance .p384 .p386 := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, v, p, md, di, fits, si, c⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨ext, gpr, taken, fall⟩ := attest_jcc8_step 7 0x16 m on
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step
  have tbl : KernelTables x y := by unfold KernelTables; rw [ext]
  exact ⟨tbl, by rw [fall c, pc]; rfl, kp.of_gpr gpr, v, p, md.at_jump gpr ext,
    (reg_of_gpr gpr _).trans di, fits, (reg_of_gpr gpr _).trans si⟩

theorem s386 : Advance .p386 .p389 := by
  intro E h w g x y i es ok inv on my step src
  obtain ⟨pc, kp, v, p, md, di, fits, si⟩ := src
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, same⟩ := row_step_quiet F406310.row406386 m on pc step rfl
  have addr : (x.regValue .r14 + 0).toNat = E.d := by
    rw [md.1.2.2.1]; exact toNat_lit_add (X := E.d) (k := 0) rfl (by have := ok.dHi; omega)
  have read := load64 m on addr md.2.1.1.1 (by have := ok.dLo; omega) (by have := ok.dHi; omega)
  have w : y.regValue .rdi = x.regValue .rdi + memLoad x.external (x.regValue .r14 + 0) 64 := eff.writes
  rw [di, read, ofNat_add', Nat.add_comm p E.b] at w
  exact ⟨tbl, eff.rip, kept% eff kp, v, p, mid% eff md same, w, fits, (show y.regValue .rsi = x.regValue .rsi from reg% eff 6).trans si⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Bstr
