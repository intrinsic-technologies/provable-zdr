import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.TstrChecks

/-! Check the slice length before advancing the decoder and entering UTF-8 validation. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Tstr
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census.F406060
open X86 X86Proofs X86.UserProcess X86.Helpers AttestEnc Sub.Kept.RegRows.R406060

theorem V3.regs {C : TCtx} {x y : KernelState} {n p} (v : V3 C (snap x) n p)
    (ax : y.regValue .rax = x.regValue .rax) (dx : y.regValue .rdx = x.regValue .rdx)
    (di : y.regValue .rdi = x.regValue .rdi) : V3 C (snap y) n p :=
  ⟨v.1, ax.trans v.2.1, dx.trans v.2.2.1, di.trans v.2.2.2⟩

theorem step_09c {C : TCtx} : PostStep C .p09c := by
  intro h x w y i es h' v inv dst sel step src
  obtain ⟨pc, pb, n, p, val⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, mem⟩ := row_step_quiet row40609c m sel pc step rfl
  have regs := reg40609c inv sel (by rw [pc]; rfl) step
  have base := pb.keep_regs regs (by decide) (fun z _ _ => mem z)
  have cx : y.regValue .rcx = x.regValue .rdx := eff.writes
  exact ⟨selected_of_tables tbl sel, .p09f, eff.rip, base, n, p,
    val.regs (regs _ (by decide)) (regs _ (by decide)) (regs _ (by decide)), cx.trans val.2.2.1⟩

theorem step_09f {C : TCtx} : PostStep C .p09f := by
  intro h x w y i es h' v inv dst sel step src
  obtain ⟨pc, pb, n, p, val, cx⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, mem⟩ := row_step_quiet row40609f m sel pc step rfl
  have regs := reg40609f inv sel (by rw [pc]; rfl) step
  have base := pb.keep_regs regs (by decide) (fun z _ _ => mem z)
  have sub : y.regValue .rcx = x.regValue .rcx - x.regValue .rdi := eff.writes
  exact ⟨selected_of_tables tbl sel, .p0a2, eff.rip, base, n, p,
    val.regs (regs _ (by decide)) (regs _ (by decide)) (regs _ (by decide)),
    sub.trans (congr (congrArg (fun a b : BitVec 64 => a-b) cx) val.2.2.2)⟩

theorem step_0a2 {C : TCtx} (F : TFacts C) : PostStep C .p0a2 := by
  intro h x w y i es h' v inv dst sel step src
  obtain ⟨pc, pb, n, p, val, cx⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, mem⟩ := row_step_quiet row4060a2 m sel pc step rfl
  have regs := reg4060a2 inv sel (by rw [pc]; rfl) step
  have base := pb.keep_regs regs (by decide) (fun z _ _ => mem z)
  obtain ⟨_, fit, nlt⟩ := MapMaxDraft.mapMax_cborHead_bounds val.1.2.2
  have bh := F.b_hi
  have small : C.raw.size < 2^64 := by omega
  have cf : (StatusFlags.ofRFLAGS y.RFLAGS).CF = (cmpSpec (x.regValue .rax) (x.regValue .rcx)).CF := eff.flags.1
  have zf : (StatusFlags.ofRFLAGS y.RFLAGS).ZF = (cmpSpec (x.regValue .rax) (x.regValue .rcx)).ZF := eff.flags.2.2.2.1
  refine ⟨selected_of_tables tbl sel, .p0a5, eff.rip, base, n, p,
    val.regs (regs _ (by decide)) (regs _ (by decide)) (regs _ (by decide)), ?_⟩
  intro take
  change ((StatusFlags.ofRFLAGS y.RFLAGS).CF || (StatusFlags.ofRFLAGS y.RFLAGS).ZF) = true at take
  have ax : x.regValue .rax = BitVec.ofNat 64 n := val.2.1
  simp only [snap_reg] at cx
  rw [cf, zf, cmp_cf_eq, cmp_zf_eq, ax, cx, Take.sub_ofNat fit small,
    MapMaxDraft.ofNat_toNat nlt, MapMaxDraft.ofNat_toNat (by omega : C.raw.size - p < 2^64)] at take
  simp only [Bool.or_eq_true, decide_eq_true_eq] at take
  omega

theorem step_0a5 {C : TCtx} : PostStep C .p0a5 := by
  intro h x w y i es h' v inv dst sel step src
  obtain ⟨pc, pb, n, p, val, fits⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨_, ext, gpr, dest⟩ := JumpForm.step_exact (.jcc8 6 0x17) m sel (by rw [pc]; decide)
    (by rw [pc]; decide) (by rw [pc]; decide +kernel) step
  have base := PB.gpr gpr ext pb
  have selY : Control.selected y := by simpa only [Control.selected, ext] using sel
  dsimp only at dest
  rw [MapMaxDraft.cond6, pc] at dest
  cases hz : (StatusFlags.ofRFLAGS x.RFLAGS).CF || (StatusFlags.ofRFLAGS x.RFLAGS).ZF
  · exact ⟨selY, .p0a7, by rw [snap_rip, dest, hz]; rfl, base⟩
  · exact ⟨selY, .p0be, by rw [snap_rip, dest, hz]; rfl, base, n, p,
      val.regs (reg_of_gpr gpr _) (reg_of_gpr gpr _) (reg_of_gpr gpr _), fits hz⟩

theorem step_0be {C : TCtx} : PostStep C .p0be := by
  intro h x w y i es h' v inv dst sel step src
  obtain ⟨pc, pb, n, p, val, fits⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, mem⟩ := row_step_quiet row4060be m sel pc step rfl
  have regs := reg4060be inv sel (by rw [pc]; rfl) step
  have base := pb.keep_regs regs (by decide) (fun z _ _ => mem z)
  have si : y.regValue .rsi = x.regValue .rdi := eff.writes
  exact ⟨selected_of_tables tbl sel, .p0c1, eff.rip, base, n, p,
    val.regs (regs _ (by decide)) (regs _ (by decide)) (regs _ (by decide)), fits, si.trans val.2.2.2⟩

theorem step_0c1 {C : TCtx} (F : TFacts C) : PostStep C .p0c1 := by
  intro h x w y i es h' v inv dst sel step src
  obtain ⟨pc, pb, n, p, val, fits, si⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, mem⟩ := row_step_quiet row4060c1 m sel pc step rfl
  have regs := reg4060c1 inv sel (by rw [pc]; rfl) step
  have base := pb.keep_regs regs (by decide) (fun z _ _ => mem z)
  have bh := F.b_hi
  have ax : x.regValue .rax = BitVec.ofNat 64 n := val.2.1
  simp only [snap_reg] at si
  have add : y.regValue .rsi = x.regValue .rsi + x.regValue .rax := eff.writes
  have cf : (StatusFlags.ofRFLAGS y.RFLAGS).CF = (addSpec (x.regValue .rsi) (x.regValue .rax)).2.CF := eff.flags.1
  refine ⟨selected_of_tables tbl sel, .p0c4, eff.rip, base, n, p,
    val.regs (regs _ (by decide)) (regs _ (by decide)) (regs _ (by decide)), fits,
    add.trans ((congr (congrArg (fun a b : BitVec 64 => a+b) si) ax).trans Take.add_ofNat), ?_⟩
  change (StatusFlags.ofRFLAGS y.RFLAGS).CF = false
  rw [cf]
  show decide (_ ≠ _) = false
  rw [si, ax, decide_eq_false_iff_not, Decidable.not_not, BitVec.toNat_add,
    MapMaxDraft.ofNat_toNat (by omega : p < 2^64), MapMaxDraft.ofNat_toNat (by omega : n < 2^64)]
  exact Nat.mod_eq_of_lt (by omega)

theorem step_0c4 {C : TCtx} : PostStep C .p0c4 := by
  intro h x w y i es h' v inv dst sel step src
  obtain ⟨pc, pb, n, p, val, fits, si, cf⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨_, ext, gpr, dest⟩ := JumpForm.step_exact (.jcc32 2 0x000001d4) m sel (by rw [pc]; decide)
    (by rw [pc]; decide) (by rw [pc]; decide +kernel) step
  have base := PB.gpr gpr ext pb
  have selY : Control.selected y := by simpa only [Control.selected, ext] using sel
  dsimp only at dest
  change (StatusFlags.ofRFLAGS x.RFLAGS).CF = false at cf
  rw [AttestEnc.condHolds_2, cf, pc] at dest
  exact ⟨selY, .p0ca, dest, base, n, p, val.regs (reg_of_gpr gpr _) (reg_of_gpr gpr _) (reg_of_gpr gpr _), fits, (reg_of_gpr gpr _).trans si⟩

theorem step_0ca {C : TCtx} (F : TFacts C) : PostStep C .p0ca := by
  intro h x w y i es h' v inv dst sel step src
  obtain ⟨pc, pb, n, p, val, fits, si⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, mem⟩ := row_step_quiet row4060ca m sel pc step rfl
  have regs := reg4060ca inv sel (by rw [pc]; rfl) step
  have base := pb.keep_regs regs (by decide) (fun z _ _ => mem z)
  have bh := F.b_hi
  have dx : x.regValue .rdx = BitVec.ofNat 64 C.raw.size := val.2.2.1
  simp only [snap_reg] at si
  have cf : (StatusFlags.ofRFLAGS y.RFLAGS).CF = (cmpSpec (x.regValue .rsi) (x.regValue .rdx)).CF := eff.flags.1
  have zf : (StatusFlags.ofRFLAGS y.RFLAGS).ZF = (cmpSpec (x.regValue .rsi) (x.regValue .rdx)).ZF := eff.flags.2.2.2.1
  refine ⟨selected_of_tables tbl sel, .p0cd, eff.rip, base, n, p,
    val.regs (regs _ (by decide)) (regs _ (by decide)) (regs _ (by decide)), fits, (regs _ (by decide)).trans si, ?_⟩
  change ((StatusFlags.ofRFLAGS y.RFLAGS).CF || (StatusFlags.ofRFLAGS y.RFLAGS).ZF) = true
  rw [cf, zf, cmp_cf_eq, cmp_zf_eq, si, dx, MapMaxDraft.ofNat_toNat (by omega : p+n < 2^64),
    MapMaxDraft.ofNat_toNat (by omega : C.raw.size < 2^64), Take.or_decide]
  exact decide_eq_true fits

theorem step_0cd {C : TCtx} : PostStep C .p0cd := by
  intro h x w y i es h' v inv dst sel step src
  obtain ⟨pc, pb, n, p, val, fits, si, cond⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨_, ext, gpr, dest⟩ := JumpForm.step_exact (.jcc32 7 0x000001cb) m sel (by rw [pc]; decide)
    (by rw [pc]; decide) (by rw [pc]; decide +kernel) step
  have base := PB.gpr gpr ext pb
  have selY : Control.selected y := by simpa only [Control.selected, ext] using sel
  dsimp only at dest
  change ((StatusFlags.ofRFLAGS x.RFLAGS).CF || (StatusFlags.ofRFLAGS x.RFLAGS).ZF) = true at cond
  rw [AttestEnc.condHolds_7, cond, pc] at dest
  exact ⟨selY, .p0d3, dest, base, n, p, val.regs (reg_of_gpr gpr _) (reg_of_gpr gpr _) (reg_of_gpr gpr _), fits, (reg_of_gpr gpr _).trans si⟩

theorem step_0d3 {C : TCtx} (F : TFacts C) : PostStep C .p0d3 := by
  intro h x w y i es h' v inv dst sel step src
  obtain ⟨pc, pb, n, p, val, fits, si⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, mem⟩ := row_step_quiet row4060d3 m sel pc step rfl
  have regs := reg4060d3 inv sel (by rw [pc]; rfl) step
  have base := pb.keep_regs regs (by decide) (fun z _ _ => mem z)
  have r8 : y.regValue .r8 = memLoad x.external (x.regValue .r14 + 0) 64 := eff.writes
  have lo := F.d_lo
  have hi := F.d_hi
  have bh := F.b_hi
  have od := F.od
  unfold MapMaxDraft.Apart at od
  refine ⟨selected_of_tables tbl sel, .p0d6, eff.rip, base, n, p,
    val.regs (regs _ (by decide)) (regs _ (by decide)) (regs _ (by decide)), fits, (regs _ (by decide)).trans si, r8.trans ?_⟩
  exact ref_load m sel (r14_addr F pb 0 (by decide)) (by omega) (by omega) (by omega)
    val.1.2.1.1 (fun j hj => pb.2.2.2.2 _ (by rcases od with h | h <;> omega) (by omega))

theorem step_0d6 {C : TCtx} : PostStep C .p0d6 := by
  intro h x w y i es h' v inv dst sel step src
  obtain ⟨pc, pb, n, p, val, fits, si, r8⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, mem⟩ := row_step_quiet row4060d6 m sel pc step rfl
  have regs := reg4060d6 inv sel (by rw [pc]; rfl) step
  have base := pb.keep_regs regs (by decide) (fun z _ _ => mem z)
  have rc : y.regValue .rcx = x.regValue .r8 + x.regValue .rdi := by
    rw [show y.regValue .rcx = _ from eff.writes]
    show AddrMode.reg64 8 (attemptState x i.bits) +
      (AddrMode.reg64 7 (attemptState x i.bits) <<< (0 : Nat)) + BitVec.ofNat 64 0 = _
    rw [BitVec.shiftLeft_zero, BitVec.add_zero]
    rfl
  exact ⟨selected_of_tables tbl sel, .p0da, eff.rip, base, n, p, val.1, fits,
    (regs _ (by decide)).trans val.2.1, (regs _ (by decide)).trans si,
    rc.trans ((congr (congrArg (fun a b : BitVec 64 => a+b) r8) val.2.2.2).trans Take.add_ofNat)⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Tstr
