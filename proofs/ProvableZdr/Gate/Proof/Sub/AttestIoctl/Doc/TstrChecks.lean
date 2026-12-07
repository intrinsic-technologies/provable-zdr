import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.TstrDefs

/-! The text decoder tests the header tag and major type, then loads the length and position. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Tstr
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census.F406060
open X86 X86Proofs X86.UserProcess X86.Helpers AttestEnc Sub.Kept.RegRows.R406060

def bodyRegs : List Syntax.Reg := [.rsp, .rbx, .r14, .r12, .r13, .r15]

theorem PB.keep_regs {C : TCtx} {x y : KernelState} (pb : PB C (snap x)) {assigned : List Syntax.Reg}
    (regs : ∀ r : Syntax.Reg, r ∉ assigned → y.regValue r = x.regValue r)
    (safe : bodyRegs.all (fun r => !assigned.contains r) = true)
    (mem : ∀ z, ¬ (C.o ≤ z ∧ z < C.o + 16) → ¬ (C.d + 16 ≤ z ∧ z < C.d + 24) →
      Control.gateByte y z = Control.gateByte x z) : PB C (snap y) := by
  have keep (r) (hr : r ∈ bodyRegs) := regs r (by simpa using List.all_eq_true.mp safe r hr)
  exact PB.step (keep _ (by decide)) (keep _ (by decide)) (keep _ (by decide))
    (keep _ (by decide)) (keep _ (by decide)) (keep _ (by decide)) mem pb

theorem HeadPos.keep {C : TCtx} {x y : KernelState} (pos : HeadPos C (snap x))
    (mem : ∀ z, Control.gateByte y z = Control.gateByte x z) : HeadPos C (snap y) :=
  fun j hj => (mem _).trans (pos j hj)

theorem ref_load {h x s} (m : Control.MachineControl h x) (on : Control.selected x)
    {addr : BitVec 64} {a n : Nat} (address : addr.toNat = a)
    (lo : 0x408000 ≤ a) (hi : a + 8 ≤ 0x554728) (lt : n < 2 ^ 64)
    (word : wordAt s a n)
    (same : ∀ j < 8, Control.gateByte x (a+j) = Control.gateByte s (a+j)) :
    memLoad x.external addr 64 = BitVec.ofNat 64 n := by
  apply AttestWord.memLoad_eq m on
  · rw [address]
    exact fun j hj => (same j hj).trans (MapMaxDraft.mapMax_attest_of_word lt word j hj)
  · rwa [address]
  · rwa [address]

theorem r14_addr {C : TCtx} {x : KernelState} (F : TFacts C) (pb : PB C (snap x))
    (k : Nat) (hk : k ≤ 0x20) : (x.regValue .r14 + BitVec.ofNat 64 k).toNat = C.d + k := by
  have hi := F.d_hi
  have dr : (x.regValue .r14).toNat = C.d := (congrArg BitVec.toNat pb.2.2.1).trans F.d_eq
  rw [BitVec.toNat_add, dr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2^64)]
  exact Nat.mod_eq_of_lt (by omega)

theorem step_078 {C : TCtx} (F : TFacts C) : PostStep C .p078 := by
  intro h x w y i es h' v inv dst sel step src
  obtain ⟨pc, pb, pos⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, mem⟩ := row_step_quiet row406078 m sel pc step rfl
  have regs := reg406078 inv sel (by rw [pc]; rfl) step
  have base := pb.keep_regs regs (by decide) (fun z _ _ => mem z)
  have zf : (StatusFlags.ofRFLAGS y.RFLAGS).ZF =
      (cmpSpec (memLoad x.external (x.regValue .rsp + 8) 8) 1).ZF := eff.flags.2.2.2.1
  have sp : x.regValue .rsp = 0x447990 := pb.1
  refine ⟨selected_of_tables tbl sel, .p07d, eff.rip, base, pos.keep mem, ?_⟩
  intro fl err
  have rd := MapMaxDraft.byte_load m sel (a := 0x447998)
    ((pb.2.2.2.2.low F (by decide : 0x447998 < 0x4479d0)).trans err) (by decide) (by decide)
  change (StatusFlags.ofRFLAGS y.RFLAGS).ZF = false at fl
  rw [zf, cmp_zf_eq, sp] at fl
  change decide ((memLoad x.external 0x447998 8).toNat = 1) = false at fl
  rw [rd] at fl; contradiction

theorem step_07d {C : TCtx} : PostStep C .p07d := by
  intro h x w y i es h' v inv dst sel step src
  obtain ⟨pc, pb, pos, test⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨_, ext, gpr, dest⟩ := JumpForm.step_exact (.jcc8 5 0x07) m sel (by rw [pc]; decide)
    (by rw [pc]; decide) (by rw [pc]; decide +kernel) step
  have base := PB.gpr gpr ext pb
  have selY : Control.selected y := by simpa only [Control.selected, ext] using sel
  dsimp only at dest
  rw [AttestEnc.condHolds_5, pc] at dest
  cases hz : (StatusFlags.ofRFLAGS x.RFLAGS).ZF
  · exact ⟨selY, .p086, by rw [snap_rip, dest, hz]; rfl, base, pos.keep (gateByte_of_ext ext), test hz⟩
  · exact ⟨selY, .p07f, by rw [snap_rip, dest, hz]; rfl, base⟩

theorem step_07f {C : TCtx} : PostStep C .p07f := by
  intro h x w y i es h' v inv dst sel step src
  obtain ⟨pc, pb⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, mem⟩ := row_step_quiet row40607f m sel pc step rfl
  have regs := reg40607f inv sel (by rw [pc]; rfl) step
  have base := pb.keep_regs regs (by decide) (fun z _ _ => mem z)
  exact ⟨selected_of_tables tbl sel, .p084, eff.rip, base⟩

theorem step_084 {C : TCtx} : PostStep C .p084 := by
  intro h x w y i es h' v inv dst sel step src
  obtain ⟨pc, pb⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨_, ext, gpr, dest⟩ := JumpForm.step_exact (.jmp8 0x27) m sel (by rw [pc]; decide)
    (by rw [pc]; decide) (by rw [pc]; decide +kernel) step
  have base := PB.gpr gpr ext pb
  have selY : Control.selected y := by simpa only [Control.selected, ext] using sel
  dsimp only at dest
  exact ⟨selY, .p0ad, by rw [snap_rip, dest, pc]; rfl, base⟩

theorem step_086 {C : TCtx} : PostStep C .p086 := by
  intro h x w y i es h' v inv dst sel step src
  obtain ⟨pc, pb, pos, ok⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, mem⟩ := row_step_quiet row406086 m sel pc step rfl
  have regs := reg406086 inv sel (by rw [pc]; rfl) step
  have base := pb.keep_regs regs (by decide) (fun z _ _ => mem z)
  exact ⟨selected_of_tables tbl sel, .p088, eff.rip, base, pos.keep mem, ok⟩

theorem step_088 {C : TCtx} (F : TFacts C) : PostStep C .p088 := by
  intro h x w y i es h' v inv dst sel step src
  obtain ⟨pc, pb, pos, ok⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, mem⟩ := row_step_quiet row406088 m sel pc step rfl
  have regs := reg406088 inv sel (by rw [pc]; rfl) step
  have base := pb.keep_regs regs (by decide) (fun z _ _ => mem z)
  have zf : (StatusFlags.ofRFLAGS y.RFLAGS).ZF =
      (cmpSpec (memLoad x.external (x.regValue .rsp + 16) 8) 3).ZF := eff.flags.2.2.2.1
  have sp : x.regValue .rsp = 0x447990 := pb.1
  refine ⟨selected_of_tables tbl sel, .p08d, eff.rip, base, pos.keep mem, ok, ?_⟩
  intro z
  obtain ⟨_, tag, n, p, major, _⟩ := F.head.resolve_right ok
  have rd := MapMaxDraft.byte_load m sel (a := 0x4479a0)
    ((pb.2.2.2.2.low F (by decide : 0x4479a0 < 0x4479d0)).trans major) (by decide) (by decide)
  change (StatusFlags.ofRFLAGS y.RFLAGS).ZF = true at z
  rw [zf, cmp_zf_eq, sp] at z
  change decide ((memLoad x.external 0x4479a0 8).toNat = 3) = true at z
  rw [rd] at z
  exact major.trans (congrArg some (UInt8.toNat_inj.mp (of_decide_eq_true z)))

theorem step_08d {C : TCtx} (F : TFacts C) : PostStep C .p08d := by
  intro h x w y i es h' v inv dst sel step src
  obtain ⟨pc, pb, pos, ok, test⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨_, ext, gpr, dest⟩ := JumpForm.step_exact (.jcc8 5 0x1e) m sel (by rw [pc]; decide)
    (by rw [pc]; decide) (by rw [pc]; decide +kernel) step
  have base := PB.gpr gpr ext pb
  have selY : Control.selected y := by simpa only [Control.selected, ext] using sel
  dsimp only at dest
  rw [AttestEnc.condHolds_5, pc] at dest
  cases hz : (StatusFlags.ofRFLAGS x.RFLAGS).ZF
  · exact ⟨selY, .p0ad, by rw [snap_rip, dest, hz]; rfl, base⟩
  · obtain ⟨_, tag, n, p, maj, count, dec, head⟩ := F.head.resolve_right ok
    have tagEq : tag = 3 := Option.some.inj (maj.symm.trans (test hz))
    subst tag
    exact ⟨selY, .p08f, by rw [snap_rip, dest, hz]; rfl, base, pos.keep (gateByte_of_ext ext),
      n, p, count, dec, head (.inr (.inl rfl))⟩

theorem step_08f {C : TCtx} (F : TFacts C) : PostStep C .p08f := by
  intro h x w y i es h' v inv dst sel step src
  obtain ⟨pc, pb, pos, n, p, hd⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, mem⟩ := row_step_quiet row40608f m sel pc step rfl
  have regs := reg40608f inv sel (by rw [pc]; rfl) step
  have base := pb.keep_regs regs (by decide) (fun z _ _ => mem z)
  have sp : x.regValue .rsp = 0x447990 := pb.1
  have ax : y.regValue .rax = memLoad x.external (x.regValue .rsp + 0x18) 64 := eff.writes
  refine ⟨selected_of_tables tbl sel, .p094, eff.rip, base, pos.keep mem, n, p, hd, ax.trans ?_⟩
  exact ref_load m sel (a := 0x4479a8) (by rw [sp]; rfl) (by decide) (by decide)
    (MapMaxDraft.mapMax_cborHead_bounds hd.2.2).2.2 hd.1 (fun j hj => pb.2.2.2.2.low F (by omega))

theorem step_094 {C : TCtx} (F : TFacts C) : PostStep C .p094 := by
  intro h x w y i es h' v inv dst sel step src
  obtain ⟨pc, pb, pos, n, p, hd, ax⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, mem⟩ := row_step_quiet row406094 m sel pc step rfl
  have regs := reg406094 inv sel (by rw [pc]; rfl) step
  have base := pb.keep_regs regs (by decide) (fun z _ _ => mem z)
  have dx : y.regValue .rdx = memLoad x.external (x.regValue .r14 + 8) 64 := eff.writes
  have lo := F.d_lo
  have hi := F.d_hi
  have bh := F.b_hi
  have od := F.od
  unfold MapMaxDraft.Apart at od
  refine ⟨selected_of_tables tbl sel, .p098, eff.rip, base, pos.keep mem, n, p, hd,
    (regs _ (by decide)).trans ax, dx.trans ?_⟩
  exact ref_load m sel (r14_addr F pb 8 (by decide)) (by omega) (by omega) (by omega)
    hd.2.1.2.1 (fun j hj => pb.2.2.2.2 _ (by rcases od with h | h <;> omega) (by omega))

theorem step_098 {C : TCtx} (F : TFacts C) : PostStep C .p098 := by
  intro h x w y i es h' v inv dst sel step src
  obtain ⟨pc, pb, pos, n, p, hd, ax, dx⟩ := src
  simp only [snap_rip] at pc
  have m := inv.endpoint.refined.machine
  obtain ⟨tbl, eff, mem⟩ := row_step_quiet row406098 m sel pc step rfl
  have regs := reg406098 inv sel (by rw [pc]; rfl) step
  have base := pb.keep_regs regs (by decide) (fun z _ _ => mem z)
  have di : y.regValue .rdi = memLoad x.external (x.regValue .r14 + 16) 64 := eff.writes
  have lo := F.d_lo
  have hi := F.d_hi
  have bh := F.b_hi
  have fit := (MapMaxDraft.mapMax_cborHead_bounds hd.2.2).2.1
  refine ⟨selected_of_tables tbl sel, .p09c, eff.rip, base, n, p, hd,
    (regs _ (by decide)).trans ax, (regs _ (by decide)).trans dx, di.trans ?_⟩
  exact ref_load m sel (r14_addr F pb 16 (by decide)) (by omega) (by omega) (by omega)
    hd.2.1.2.2.1 pos

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Tstr
