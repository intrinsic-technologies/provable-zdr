import ProvableZdr.Gate.Census.IdleScrub
import ProvableZdr.Gate.Contracts.CallSetup.DispatcherRun
import ProvableZdr.Gate.Contracts.CallSetup.IndexedArrival
import ProvableZdr.Gate.Contracts.CallSetup.VisibleHistory

/-! # Bounds on the 5 indexed switch tables in gate text

Proves that whenever PID 1 executes any of the 5 indirect table jumps (`GateJumpTable`),
its table index satisfies `(j.index s).toNat < j.count`:
* `.mainOp` (`0x400bd7`, `< 6`) via `0x400bcd` (`lea`) → `0x400bd2` (`cmp $5, %eax`) → `0x400bd5` (`ja`);
* `.mainTag` (`0x400c02`, `< 5`) via `0x400bf1` (`lea`) → `0x400bf9` (`cmp $4, %eax`) → `0x400bfc` (`ja`);
* `.mainPhase` (`0x400d21`, `< 4`) via `0x400d17` (`cmp $3, %rax`) → `0x400d1b` (`ja`);
* `.phase` (`0x4011c0`, `< 6`) via `0x4011b4` (`lea`) → `0x4011b7` (`cmp $5, %eax`) → `0x4011ba` (`ja`);
* `.panicFormat` (`0x405ef2`, `< 4`) via `0x405ee4` (`add`) → `0x405ee8` (`cmp $3, %r8d`) → `0x405eec` (`ja`).

Provides both:
* the 14 single-step guard lemmas and `SwitchGuardedCtx` / `SwitchGuarded` (for the forward
  joint induction with `StackAligned`); and
* `switch_bound_of_prior` (backward history recovery directly from `PriorTransfers h` +
  `Pid1VisibleKept` + `ReachedMachineInv`, with zero dependency on `StackAligned` or `LiveFrames`). -/

namespace ProvableZdr.Gate.Proof.Census
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift CallSetup

/-! ### Arithmetic helpers for unsigned `JA` fallthrough -/

theorem cmp32_falls_le {x : BitVec 64} {k : BitVec 32} {flags : StatusFlags}
    (hx : x.toNat < 2 ^ 32)
    (hcf : flags.CF = (cmpSpec (x.setWidth 32) k).CF)
    (hzf : flags.ZF = (cmpSpec (x.setWidth 32) k).ZF)
    (hfall : condHolds 7 flags = false) :
    x.toNat ≤ k.toNat := by
  have hlt_eq : (x.setWidth 32).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]
  rw [condHolds_7, hcf, hzf] at hfall
  change (!(decide ((x.setWidth 32).toNat < k.toNat) || (x.setWidth 32 - k == 0))) = false at hfall
  by_cases hlt : (x.setWidth 32).toNat < k.toNat
  · omega
  · have heq : x.setWidth 32 - k = 0 := by
      have h1 : decide ((x.setWidth 32).toNat < k.toNat) = false := decide_eq_false hlt
      rw [h1, Bool.false_or, Bool.not_eq_false', beq_iff_eq] at hfall
      exact hfall
    have hsw : x.setWidth 32 = k := by simpa [BitVec.sub_eq_iff_eq_add] using heq
    have := congrArg BitVec.toNat hsw
    omega

theorem cmp64_falls_le {x k : BitVec 64} {flags : StatusFlags}
    (hcf : flags.CF = (cmpSpec x k).CF)
    (hzf : flags.ZF = (cmpSpec x k).ZF)
    (hfall : condHolds 7 flags = false) :
    x.toNat ≤ k.toNat := by
  rw [condHolds_7, hcf, hzf] at hfall
  change (!(decide (x.toNat < k.toNat) || (x - k == 0))) = false at hfall
  by_cases hlt : x.toNat < k.toNat
  · omega
  · have heq : x - k = 0 := by simpa [hlt] using hfall
    have hx : x = k := by simpa [BitVec.sub_eq_iff_eq_add] using heq
    rw [hx]; exact Nat.le_refl _

private theorem zeroExtend32_lt (v : BitVec 32) : (v.setWidth 64).toNat < 2 ^ 32 := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]
  exact v.isLt

/-! ### Common register-only observed-step helper (zero `Control.locate`) -/

private theorem observed_reg {h s i u es pc bytes pre eff} (m : Control.MachineControl h s)
    (sel : Control.selected s) (ip : s.RIP = pc) (run : Engine.step P s (.run i) = .next u es)
    (limits : 0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000 ∧ pc.toNat ∉ ReleasePC.repeatString)
    (text : ∀ x ∈ codeRange pc bytes, x ∈ Img.code)
    (free : refusalFree bytes = true) (short : bytes.length < 2 ^ 32)
    (step : StepEffectAt i.tsc i.pageFaultPresent pre (codeRange pc bytes) eff)
    (exactly : StepExactAt i.tsc i.pageFaultPresent pre (codeRange pc bytes) eff)
    (guard : pre (attemptState s i.bits)) :
    (eff (attemptState s i.bits)).Holds s u ∧ Control.selected u := by
  obtain ⟨ref, live, _⟩ := m.user sel
  have ready := (m.gateAt sel (ip ▸ limits.1) (ip ▸ limits.2.1)).ready (ip ▸ limits.2.2) i
  have fetch := m.fetch sel text
  obtain ⟨stored, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP bytes) s from ip ▸ fetch)
    (refusalFree_ne_nil free) short
  obtain ⟨v, actual, _, holds, ext⟩ := engineStep_of_stepExact s pid1 ref i live ready
    step exactly fetch guard (refusal_of_codeAt s bytes free stored low)
  cases (Step.Result.next.inj (run.symm.trans actual)).1
  have tables := CryptoBridge.kernelTables_of_effect holds
  refine ⟨holds,
    (tables.project KernelData.current (fun _ _ => rfl)).trans sel.1,
    tables.project (fun k => k.task? pid1) (fun _ _ => rfl) ▸ sel.2⟩

private theorem jcc8_reg_step {h s i u es} {pc target : BitVec 64} (cc : BitVec 4) (d : BitVec 8)
    (m : Control.MachineControl h s) (sel : Control.selected s) (ip : s.RIP = pc)
    (run : Engine.step P s (.run i) = .next u es)
    (limits : 0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000 ∧ pc.toNat ∉ ReleasePC.repeatString)
    (text : ∀ x ∈ codeRange pc (jccOpcode8 cc :: immBytes 8 d), x ∈ Img.code)
    (free : refusalFree (jccOpcode8 cc :: immBytes 8 d) = true)
    (short : (jccOpcode8 cc :: immBytes 8 d).length < 2 ^ 32)
    (htgt : branchTarget pc 2 (d.signExtend 64) = target)
    (htgtLo : target.toNat < 2 ^ 47)
    (hne : target ≠ pc + (2 : BitVec 64)) :
    Control.selected u ∧ (∀ r, u.regValue r = s.regValue r) ∧
      (u.RIP = target ∨ u.RIP = pc + (2 : BitVec 64)) ∧
      (u.RIP = pc + (2 : BitVec 64) → condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = false) := by
  letI := Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  obtain ⟨holds, selU⟩ := observed_reg m sel ip run limits text free short
    (jcc_rel8_effect_step pc cc d) (jcc_rel8_effect_exact pc cc d) ⟨ip, fun _ => htgt ▸ htgtLo⟩
  have dest := holds.rip
  change u.RIP = (if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) then branchTarget pc 2 (d.signExtend 64)
    else pc + 2) at dest
  rw [htgt] at dest
  refine ⟨selU, fun r => ?_, ?_, fun hfall => ?_⟩
  · have g := holds.agrees.agree (.reg (BitVec.ofNat 5 r.fin.val)) (by simp [jccEffect]) rfl
    cases r <;> exact g
  · cases hcc : condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) <;> simp [hcc] at dest <;> simp [dest]
  · cases hcc : condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) with
    | false => rfl
    | true =>
      rw [hcc] at dest
      exact (hne (dest.symm.trans hfall)).elim

private theorem jcc32_reg_step {h s i u es} {pc target : BitVec 64} (cc : BitVec 4) (d : BitVec 32)
    (m : Control.MachineControl h s) (sel : Control.selected s) (ip : s.RIP = pc)
    (run : Engine.step P s (.run i) = .next u es)
    (limits : 0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000 ∧ pc.toNat ∉ ReleasePC.repeatString)
    (text : ∀ x ∈ codeRange pc (0x0f :: jccOpcode32 cc :: immBytes 32 d), x ∈ Img.code)
    (free : refusalFree (0x0f :: jccOpcode32 cc :: immBytes 32 d) = true)
    (short : (0x0f :: jccOpcode32 cc :: immBytes 32 d).length < 2 ^ 32)
    (htgt : branchTarget pc 6 (d.signExtend 64) = target)
    (htgtLo : target.toNat < 2 ^ 47)
    (hne : target ≠ pc + (6 : BitVec 64)) :
    Control.selected u ∧ (∀ r, u.regValue r = s.regValue r) ∧
      (u.RIP = target ∨ u.RIP = pc + (6 : BitVec 64)) ∧
      (u.RIP = pc + (6 : BitVec 64) → condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = false) := by
  letI := Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  obtain ⟨holds, selU⟩ := observed_reg m sel ip run limits text free short
    (jcc_rel32_effect_step pc cc d) (jcc_rel32_effect_exact pc cc d) ⟨ip, fun _ => htgt ▸ htgtLo⟩
  have dest := holds.rip
  change u.RIP = (if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) then branchTarget pc 6 (d.signExtend 64)
    else pc + 6) at dest
  rw [htgt] at dest
  refine ⟨selU, fun r => ?_, ?_, fun hfall => ?_⟩
  · have g := holds.agrees.agree (.reg (BitVec.ofNat 5 r.fin.val)) (by simp [jccEffect]) rfl
    cases r <;> exact g
  · cases hcc : condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) <;> simp [hcc] at dest <;> simp [dest]
  · cases hcc : condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) with
    | false => rfl
    | true =>
      rw [hcc] at dest
      exact (hne (dest.symm.trans hfall)).elim

/-! ### The 14 switch-guard step lemmas -/

-- 1. mainOp (0x400bcd -> 0x400bd2 -> 0x400bd5 -> 0x400bd7, rax < 6)

theorem step_400bcd {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x400bcd) (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400bd2 ∧ (u.regValue .rax).toNat < 2 ^ 32 := by
  obtain ⟨holds, selU⟩ := observed_reg m sel ip run (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0xbcd 5 <;> decide +kernel)
    (by decide) (by decide)
    (StepEffectAt.of_model (lea_r32_rex_effect_step 0x400bcd 0x41 (by decide +kernel) 0
      (.sib 12 none 0 (.d8 0xff)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) _ _)
    (StepExactAt.of_model (lea_r32_rex_effect_exact 0x400bcd 0x41 (by decide +kernel) 0
      (.sib 12 none 0 (.d8 0xff)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) _ _) ip
  have hw : u.regValue .rax = _ := holds.writes
  exact ⟨selU, holds.rip, hw ▸ zeroExtend32_lt _⟩

theorem step_400bd2 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x400bd2) (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400bd5 ∧ u.regValue .rax = s.regValue .rax ∧
      (StatusFlags.ofRFLAGS u.RFLAGS).CF = (cmpSpec ((s.regValue .rax).setWidth 32) 5).CF ∧
      (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec ((s.regValue .rax).setWidth 32) 5).ZF := by
  obtain ⟨holds, selU⟩ := observed_reg m sel ip run (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0xbd2 3 <;> decide +kernel)
    (by decide) (by decide)
    (StepEffectAt.of_model (cmp_r32_imm8_effect_step 0x400bd2 0xf8 0x5 (by decide +kernel) (by decide +kernel)) _ _)
    (StepExactAt.of_model (cmp_r32_imm8_effect_exact 0x400bd2 0xf8 0x5 (by decide +kernel) (by decide +kernel)) _ _) ip
  exact ⟨selU, holds.rip, holds.agrees.agree (.reg 0) (by simp) rfl, holds.flags.1, holds.flags.2.2.2.1⟩

theorem step_400bd5 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x400bd5) (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.regValue .rax = s.regValue .rax ∧
      (u.RIP = 0x400bf1 ∨ u.RIP = 0x400bd7) ∧
      (u.RIP = 0x400bd7 → condHolds 7 (StatusFlags.ofRFLAGS s.RFLAGS) = false) := by
  obtain ⟨selU, hregs, hdest, hfall⟩ := jcc8_reg_step (target := 0x400bf1) 7 0x1a m sel ip run
    (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0xbd5 2 <;> decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨selU, hregs .rax, hdest, hfall⟩

-- 2. mainTag (0x400bf1 -> 0x400bf9 -> 0x400bfc -> 0x400c02, rax < 5)

theorem step_400bf1 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x400bf1) (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400bf9 ∧ (u.regValue .rax).toNat < 2 ^ 32 := by
  obtain ⟨holds, selU⟩ := observed_reg m sel ip run (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0xbf1 8 <;> decide +kernel)
    (by decide) (by decide)
    (StepEffectAt.of_model (lea_r32_rex_effect_step 0x400bf1 0x41 (by decide +kernel) 0
      (.sib 12 none 0 (.d32 0xffffff7f)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) _ _)
    (StepExactAt.of_model (lea_r32_rex_effect_exact 0x400bf1 0x41 (by decide +kernel) 0
      (.sib 12 none 0 (.d32 0xffffff7f)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) _ _) ip
  have hw : u.regValue .rax = _ := holds.writes
  exact ⟨selU, holds.rip, hw ▸ zeroExtend32_lt _⟩

theorem step_400bf9 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x400bf9) (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400bfc ∧ u.regValue .rax = s.regValue .rax ∧
      (StatusFlags.ofRFLAGS u.RFLAGS).CF = (cmpSpec ((s.regValue .rax).setWidth 32) 4).CF ∧
      (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec ((s.regValue .rax).setWidth 32) 4).ZF := by
  obtain ⟨holds, selU⟩ := observed_reg m sel ip run (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0xbf9 3 <;> decide +kernel)
    (by decide) (by decide)
    (StepEffectAt.of_model (cmp_r32_imm8_effect_step 0x400bf9 0xf8 0x4 (by decide +kernel) (by decide +kernel)) _ _)
    (StepExactAt.of_model (cmp_r32_imm8_effect_exact 0x400bf9 0xf8 0x4 (by decide +kernel) (by decide +kernel)) _ _) ip
  exact ⟨selU, holds.rip, holds.agrees.agree (.reg 0) (by simp) rfl, holds.flags.1, holds.flags.2.2.2.1⟩

theorem step_400bfc {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x400bfc) (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.regValue .rax = s.regValue .rax ∧
      (u.RIP = 0x4009a6 ∨ u.RIP = 0x400c02) ∧
      (u.RIP = 0x400c02 → condHolds 7 (StatusFlags.ofRFLAGS s.RFLAGS) = false) := by
  obtain ⟨selU, hregs, hdest, hfall⟩ := jcc32_reg_step (target := 0x4009a6) 7 0xfffffda4 m sel ip run
    (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0xbfc 6 <;> decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨selU, hregs .rax, hdest, hfall⟩

-- 3. mainPhase (0x400d17 -> 0x400d1b -> 0x400d21, 64-bit rax < 4)

theorem step_400d17 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x400d17) (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400d1b ∧ u.regValue .rax = s.regValue .rax ∧
      (StatusFlags.ofRFLAGS u.RFLAGS).CF = (cmpSpec (s.regValue .rax) 3).CF ∧
      (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec (s.regValue .rax) 3).ZF := by
  obtain ⟨holds, selU⟩ := observed_reg m sel ip run (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0xd17 4 <;> decide +kernel)
    (by decide) (by decide)
    (StepEffectAt.of_model (cmp_r64_imm8_effect_step 0x400d17 0x48 0xf8 0x3
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) _ _)
    (StepExactAt.of_model (cmp_r64_imm8_effect_exact 0x400d17 0x48 0xf8 0x3
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) _ _) ip
  exact ⟨selU, holds.rip, holds.agrees.agree (.reg 0) (by simp) rfl, holds.flags.1, holds.flags.2.2.2.1⟩

theorem step_400d1b {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x400d1b) (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.regValue .rax = s.regValue .rax ∧
      (u.RIP = 0x40105c ∨ u.RIP = 0x400d21) ∧
      (u.RIP = 0x400d21 → condHolds 7 (StatusFlags.ofRFLAGS s.RFLAGS) = false) := by
  obtain ⟨selU, hregs, hdest, hfall⟩ := jcc32_reg_step (target := 0x40105c) 7 0x33b m sel ip run
    (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0xd1b 6 <;> decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨selU, hregs .rax, hdest, hfall⟩

-- 4. phase (0x4011b4 -> 0x4011b7 -> 0x4011ba -> 0x4011c0, rax < 6)

theorem step_4011b4 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x4011b4) (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4011b7 ∧ (u.regValue .rax).toNat < 2 ^ 32 := by
  obtain ⟨holds, selU⟩ := observed_reg m sel ip run (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x11b4 3 <;> decide +kernel)
    (by decide) (by decide)
    (StepEffectAt.of_model (lea_r32_effect_step 0x4011b4 0 (.base 2 (.d8 0xff))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) _ _)
    (StepExactAt.of_model (lea_r32_effect_exact 0x4011b4 0 (.base 2 (.d8 0xff))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) _ _) ip
  have hw : u.regValue .rax = _ := holds.writes
  exact ⟨selU, holds.rip, hw ▸ zeroExtend32_lt _⟩

theorem step_4011b7 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x4011b7) (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4011ba ∧ u.regValue .rax = s.regValue .rax ∧
      (StatusFlags.ofRFLAGS u.RFLAGS).CF = (cmpSpec ((s.regValue .rax).setWidth 32) 5).CF ∧
      (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec ((s.regValue .rax).setWidth 32) 5).ZF := by
  obtain ⟨holds, selU⟩ := observed_reg m sel ip run (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x11b7 3 <;> decide +kernel)
    (by decide) (by decide)
    (StepEffectAt.of_model (cmp_r32_imm8_effect_step 0x4011b7 0xf8 0x5 (by decide +kernel) (by decide +kernel)) _ _)
    (StepExactAt.of_model (cmp_r32_imm8_effect_exact 0x4011b7 0xf8 0x5 (by decide +kernel) (by decide +kernel)) _ _) ip
  exact ⟨selU, holds.rip, holds.agrees.agree (.reg 0) (by simp) rfl, holds.flags.1, holds.flags.2.2.2.1⟩

theorem step_4011ba {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x4011ba) (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.regValue .rax = s.regValue .rax ∧
      (u.RIP = 0x4012ad ∨ u.RIP = 0x4011c0) ∧
      (u.RIP = 0x4011c0 → condHolds 7 (StatusFlags.ofRFLAGS s.RFLAGS) = false) := by
  obtain ⟨selU, hregs, hdest, hfall⟩ := jcc32_reg_step (target := 0x4012ad) 7 0xed m sel ip run
    (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x11ba 6 <;> decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨selU, hregs .rax, hdest, hfall⟩

-- 5. panicFormat (0x405ee4 -> 0x405ee8 -> 0x405eec -> 0x405ef2, r8 < 4)

theorem step_405ee4 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x405ee4) (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x405ee8 ∧ (u.regValue .r8).toNat < 2 ^ 32 := by
  obtain ⟨holds, selU⟩ := observed_reg m sel ip run (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x5ee4 4 <;> decide +kernel)
    (by decide) (by decide)
    (StepEffectAt.of_model (add_r32_imm8_rex_effect_step 0x405ee4 0x41 0xc0 0xe8
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) _ _)
    (StepExactAt.of_model (add_r32_imm8_rex_effect_exact 0x405ee4 0x41 0xc0 0xe8
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) _ _) ip
  have hw : u.regValue .r8 = _ := holds.writes
  exact ⟨selU, holds.rip, hw ▸ zeroExtend32_lt _⟩

theorem step_405ee8 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x405ee8) (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x405eec ∧ u.regValue .r8 = s.regValue .r8 ∧
      (StatusFlags.ofRFLAGS u.RFLAGS).CF = (cmpSpec ((s.regValue .r8).setWidth 32) 3).CF ∧
      (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec ((s.regValue .r8).setWidth 32) 3).ZF := by
  obtain ⟨holds, selU⟩ := observed_reg m sel ip run (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x5ee8 4 <;> decide +kernel)
    (by decide) (by decide)
    (StepEffectAt.of_model (cmp_r32_imm8_rex_effect_step 0x405ee8 0x41 0xf8 0x3
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) _ _)
    (StepExactAt.of_model (cmp_r32_imm8_rex_effect_exact 0x405ee8 0x41 0xf8 0x3
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) _ _) ip
  exact ⟨selU, holds.rip, holds.agrees.agree (.reg 8) (by simp) rfl, holds.flags.1, holds.flags.2.2.2.1⟩

theorem step_405eec {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x405eec) (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.regValue .r8 = s.regValue .r8 ∧
      (u.RIP = 0x405fdd ∨ u.RIP = 0x405ef2) ∧
      (u.RIP = 0x405ef2 → condHolds 7 (StatusFlags.ofRFLAGS s.RFLAGS) = false) := by
  obtain ⟨selU, hregs, hdest, hfall⟩ := jcc32_reg_step (target := 0x405fdd) 7 0xeb m sel ip run
    (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x5eec 6 <;> decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨selU, hregs .r8, hdest, hfall⟩

/-! ### Forward-invariant predicate `SwitchGuardedCtx` / `SwitchGuarded` (used by Step 5) -/

/-- The 14 interior PCs of the 5 switch guard sequences. -/
def switchInteriorPCs : List Nat :=
  [ 0x400bd2, 0x400bd5, 0x400bd7,
    0x400bf9, 0x400bfc, 0x400c02,
    0x400d1b, 0x400d21,
    0x4011b7, 0x4011ba, 0x4011c0,
    0x405ee8, 0x405eec, 0x405ef2 ]

/-- The 14 guard-source PCs preceding those 14 interior PCs. -/
def switchGuardPCs : List Nat :=
  [ 0x400bcd, 0x400bd2, 0x400bd5,
    0x400bf1, 0x400bf9, 0x400bfc,
    0x400d17, 0x400d1b,
    0x4011b4, 0x4011b7, 0x4011ba,
    0x405ee4, 0x405ee8, 0x405eec ]

def SwitchGuardedCtx (ctx : Machine.ThreadContext) : Prop :=
  (ctx.RIP = 0x400bd2 → (ctx.get .rax).toNat < 2 ^ 32) ∧
  (ctx.RIP = 0x400bd5 → (ctx.get .rax).toNat < 2 ^ 32 ∧
    (StatusFlags.ofRFLAGS ctx.RFLAGS).CF = (cmpSpec ((ctx.get .rax).setWidth 32) 5).CF ∧
    (StatusFlags.ofRFLAGS ctx.RFLAGS).ZF = (cmpSpec ((ctx.get .rax).setWidth 32) 5).ZF) ∧
  (ctx.RIP = 0x400bd7 → (ctx.get .rax).toNat < 6) ∧
  (ctx.RIP = 0x400bf9 → (ctx.get .rax).toNat < 2 ^ 32) ∧
  (ctx.RIP = 0x400bfc → (ctx.get .rax).toNat < 2 ^ 32 ∧
    (StatusFlags.ofRFLAGS ctx.RFLAGS).CF = (cmpSpec ((ctx.get .rax).setWidth 32) 4).CF ∧
    (StatusFlags.ofRFLAGS ctx.RFLAGS).ZF = (cmpSpec ((ctx.get .rax).setWidth 32) 4).ZF) ∧
  (ctx.RIP = 0x400c02 → (ctx.get .rax).toNat < 5) ∧
  (ctx.RIP = 0x400d1b →
    (StatusFlags.ofRFLAGS ctx.RFLAGS).CF = (cmpSpec (ctx.get .rax) 3).CF ∧
    (StatusFlags.ofRFLAGS ctx.RFLAGS).ZF = (cmpSpec (ctx.get .rax) 3).ZF) ∧
  (ctx.RIP = 0x400d21 → (ctx.get .rax).toNat < 4) ∧
  (ctx.RIP = 0x4011b7 → (ctx.get .rax).toNat < 2 ^ 32) ∧
  (ctx.RIP = 0x4011ba → (ctx.get .rax).toNat < 2 ^ 32 ∧
    (StatusFlags.ofRFLAGS ctx.RFLAGS).CF = (cmpSpec ((ctx.get .rax).setWidth 32) 5).CF ∧
    (StatusFlags.ofRFLAGS ctx.RFLAGS).ZF = (cmpSpec ((ctx.get .rax).setWidth 32) 5).ZF) ∧
  (ctx.RIP = 0x4011c0 → (ctx.get .rax).toNat < 6) ∧
  (ctx.RIP = 0x405ee8 → (ctx.get .r8).toNat < 2 ^ 32) ∧
  (ctx.RIP = 0x405eec → (ctx.get .r8).toNat < 2 ^ 32 ∧
    (StatusFlags.ofRFLAGS ctx.RFLAGS).CF = (cmpSpec ((ctx.get .r8).setWidth 32) 3).CF ∧
    (StatusFlags.ofRFLAGS ctx.RFLAGS).ZF = (cmpSpec ((ctx.get .r8).setWidth 32) 3).ZF) ∧
  (ctx.RIP = 0x405ef2 → (ctx.get .r8).toNat < 4)

def SwitchGuarded (s : KernelState) : Prop :=
  ∀ ctx, Control.scrubContext s = some ctx → SwitchGuardedCtx ctx

theorem switchGuardedCtx_of_not_interior {ctx : Machine.ThreadContext}
    (h : ctx.RIP.toNat ∉ switchInteriorPCs) : SwitchGuardedCtx ctx := by
  have neq (v : BitVec 64) (hv : v.toNat ∈ switchInteriorPCs) : ctx.RIP ≠ v :=
    fun eq => h (eq ▸ hv)
  refine ⟨fun e => (neq _ (by decide) e).elim, fun e => (neq _ (by decide) e).elim,
    fun e => (neq _ (by decide) e).elim, fun e => (neq _ (by decide) e).elim,
    fun e => (neq _ (by decide) e).elim, fun e => (neq _ (by decide) e).elim,
    fun e => (neq _ (by decide) e).elim, fun e => (neq _ (by decide) e).elim,
    fun e => (neq _ (by decide) e).elim, fun e => (neq _ (by decide) e).elim,
    fun e => (neq _ (by decide) e).elim, fun e => (neq _ (by decide) e).elim,
    fun e => (neq _ (by decide) e).elim, fun e => (neq _ (by decide) e).elim⟩

theorem SwitchGuarded.bound {s : KernelState} (hg : SwitchGuarded s) (sel : Control.selected s)
    (j : GateJumpTable) (atPC : s.RIP = j.pc) : (j.index s).toNat < j.count := by
  have hctx := hg _ (Control.activeContext sel.1 sel.2)
  cases j with
  | mainOp => exact hctx.2.2.1 atPC
  | mainTag => exact hctx.2.2.2.2.2.1 atPC
  | mainPhase => exact hctx.2.2.2.2.2.2.2.1 atPC
  | phase => exact hctx.2.2.2.2.2.2.2.2.2.2.1 atPC
  | panicFormat => exact hctx.2.2.2.2.2.2.2.2.2.2.2.2.2 atPC

/-- Stepping `SwitchGuardedCtx` from any of the 14 guard-source PCs. -/
theorem switchGuardedCtx_of_guard_step {h s i u es} (m : Control.MachineControl h s)
    (sel : Control.selected s) (hg : SwitchGuardedCtx (Machine.ThreadContext.capture s))
    (hmem : s.RIP.toNat ∈ switchGuardPCs) (run : Engine.step P s (.run i) = .next u es) :
    SwitchGuardedCtx (Machine.ThreadContext.capture u) := by
  have hpc : s.RIP = 0x400bcd ∨ s.RIP = 0x400bd2 ∨ s.RIP = 0x400bd5 ∨
      s.RIP = 0x400bf1 ∨ s.RIP = 0x400bf9 ∨ s.RIP = 0x400bfc ∨
      s.RIP = 0x400d17 ∨ s.RIP = 0x400d1b ∨
      s.RIP = 0x4011b4 ∨ s.RIP = 0x4011b7 ∨ s.RIP = 0x4011ba ∨
      s.RIP = 0x405ee4 ∨ s.RIP = 0x405ee8 ∨ s.RIP = 0x405eec := by
    simp only [switchGuardPCs, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with e | e | e | e | e | e | e | e | e | e | e | e | e | e <;>
      first
      | exact .inl (BitVec.toNat_inj.mp e)
      | exact .inr (.inl (BitVec.toNat_inj.mp e))
      | exact .inr (.inr (.inl (BitVec.toNat_inj.mp e)))
      | exact .inr (.inr (.inr (.inl (BitVec.toNat_inj.mp e))))
      | exact .inr (.inr (.inr (.inr (.inl (BitVec.toNat_inj.mp e)))))
      | exact .inr (.inr (.inr (.inr (.inr (.inl (BitVec.toNat_inj.mp e))))))
      | exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (BitVec.toNat_inj.mp e)))))))
      | exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (BitVec.toNat_inj.mp e))))))))
      | exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (BitVec.toNat_inj.mp e)))))))))
      | exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (BitVec.toNat_inj.mp e))))))))))
      | exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (BitVec.toNat_inj.mp e)))))))))))
      | exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (BitVec.toNat_inj.mp e))))))))))))
      | exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (BitVec.toNat_inj.mp e)))))))))))))
      | exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (BitVec.toNat_inj.mp e)))))))))))))
  rcases hpc with p | p | p | p | p | p | p | p | p | p | p | p | p | p
  · obtain ⟨_, hrip, hlt⟩ := step_400bcd m sel p run
    refine ⟨fun _ => hlt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro e; exact absurd (hrip.symm.trans e) (by decide))
  · obtain ⟨_, hrip, hrax, hcf, hzf⟩ := step_400bd2 m sel p run
    have hlt : (s.regValue .rax).toNat < 2 ^ 32 := hg.1 p
    refine ⟨?_, fun _ => ⟨by change (u.regValue .rax).toNat < 2 ^ 32; rw [hrax]; exact hlt,
        by change _ = (cmpSpec ((u.regValue .rax).setWidth 32) 5).CF; rw [hrax]; exact hcf,
        by change _ = (cmpSpec ((u.regValue .rax).setWidth 32) 5).ZF; rw [hrax]; exact hzf⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro e; exact absurd (hrip.symm.trans e) (by decide))
  · obtain ⟨_, hrax, hdest, hfall⟩ := step_400bd5 m sel p run
    by_cases he : u.RIP = 0x400bd7
    · obtain ⟨hlt, hcf, hzf⟩ := hg.2.1 p
      have hle : (s.regValue .rax).toNat ≤ (5 : BitVec 32).toNat := cmp32_falls_le hlt hcf hzf (hfall he)
      refine ⟨?_, ?_, fun _ => by change (u.regValue .rax).toNat < 6; rw [hrax]; exact Nat.lt_of_le_of_lt hle (by decide),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (intro e; exact absurd (he.symm.trans e) (by decide))
    · rcases hdest with ht | hf
      · exact switchGuardedCtx_of_not_interior (by change u.RIP.toNat ∉ switchInteriorPCs; rw [ht]; decide)
      · exact (he hf).elim
  · obtain ⟨_, hrip, hlt⟩ := step_400bf1 m sel p run
    refine ⟨?_, ?_, ?_, fun _ => hlt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro e; exact absurd (hrip.symm.trans e) (by decide))
  · obtain ⟨_, hrip, hrax, hcf, hzf⟩ := step_400bf9 m sel p run
    have hlt : (s.regValue .rax).toNat < 2 ^ 32 := hg.2.2.2.1 p
    refine ⟨?_, ?_, ?_, ?_, fun _ => ⟨by change (u.regValue .rax).toNat < 2 ^ 32; rw [hrax]; exact hlt,
        by change _ = (cmpSpec ((u.regValue .rax).setWidth 32) 4).CF; rw [hrax]; exact hcf,
        by change _ = (cmpSpec ((u.regValue .rax).setWidth 32) 4).ZF; rw [hrax]; exact hzf⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro e; exact absurd (hrip.symm.trans e) (by decide))
  · obtain ⟨_, hrax, hdest, hfall⟩ := step_400bfc m sel p run
    by_cases he : u.RIP = 0x400c02
    · obtain ⟨hlt, hcf, hzf⟩ := hg.2.2.2.2.1 p
      have hle : (s.regValue .rax).toNat ≤ (4 : BitVec 32).toNat := cmp32_falls_le hlt hcf hzf (hfall he)
      refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => by change (u.regValue .rax).toNat < 5; rw [hrax]; exact Nat.lt_of_le_of_lt hle (by decide),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (intro e; exact absurd (he.symm.trans e) (by decide))
    · rcases hdest with ht | hf
      · exact switchGuardedCtx_of_not_interior (by change u.RIP.toNat ∉ switchInteriorPCs; rw [ht]; decide)
      · exact (he hf).elim
  · obtain ⟨_, hrip, hrax, hcf, hzf⟩ := step_400d17 m sel p run
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ =>
        ⟨by change _ = (cmpSpec (u.regValue .rax) 3).CF; rw [hrax]; exact hcf,
         by change _ = (cmpSpec (u.regValue .rax) 3).ZF; rw [hrax]; exact hzf⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro e; exact absurd (hrip.symm.trans e) (by decide))
  · obtain ⟨_, hrax, hdest, hfall⟩ := step_400d1b m sel p run
    by_cases he : u.RIP = 0x400d21
    · obtain ⟨hcf, hzf⟩ := hg.2.2.2.2.2.2.1 p
      have hle : (s.regValue .rax).toNat ≤ (3 : BitVec 64).toNat := cmp64_falls_le hcf hzf (hfall he)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => by change (u.regValue .rax).toNat < 4; rw [hrax]; exact Nat.lt_of_le_of_lt hle (by decide),
        ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (intro e; exact absurd (he.symm.trans e) (by decide))
    · rcases hdest with ht | hf
      · exact switchGuardedCtx_of_not_interior (by change u.RIP.toNat ∉ switchInteriorPCs; rw [ht]; decide)
      · exact (he hf).elim
  · obtain ⟨_, hrip, hlt⟩ := step_4011b4 m sel p run
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => hlt, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro e; exact absurd (hrip.symm.trans e) (by decide))
  · obtain ⟨_, hrip, hrax, hcf, hzf⟩ := step_4011b7 m sel p run
    have hlt : (s.regValue .rax).toNat < 2 ^ 32 := hg.2.2.2.2.2.2.2.2.1 p
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ⟨by change (u.regValue .rax).toNat < 2 ^ 32; rw [hrax]; exact hlt,
        by change _ = (cmpSpec ((u.regValue .rax).setWidth 32) 5).CF; rw [hrax]; exact hcf,
        by change _ = (cmpSpec ((u.regValue .rax).setWidth 32) 5).ZF; rw [hrax]; exact hzf⟩,
      ?_, ?_, ?_, ?_⟩ <;>
      (intro e; exact absurd (hrip.symm.trans e) (by decide))
  · obtain ⟨_, hrax, hdest, hfall⟩ := step_4011ba m sel p run
    by_cases he : u.RIP = 0x4011c0
    · obtain ⟨hlt, hcf, hzf⟩ := hg.2.2.2.2.2.2.2.2.2.1 p
      have hle : (s.regValue .rax).toNat ≤ (5 : BitVec 32).toNat := cmp32_falls_le hlt hcf hzf (hfall he)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => by change (u.regValue .rax).toNat < 6; rw [hrax]; exact Nat.lt_of_le_of_lt hle (by decide),
        ?_, ?_, ?_⟩ <;>
        (intro e; exact absurd (he.symm.trans e) (by decide))
    · rcases hdest with ht | hf
      · exact switchGuardedCtx_of_not_interior (by change u.RIP.toNat ∉ switchInteriorPCs; rw [ht]; decide)
      · exact (he hf).elim
  · obtain ⟨_, hrip, hlt⟩ := step_405ee4 m sel p run
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => hlt, ?_, ?_⟩ <;>
      (intro e; exact absurd (hrip.symm.trans e) (by decide))
  · obtain ⟨_, hrip, hr8, hcf, hzf⟩ := step_405ee8 m sel p run
    have hlt : (s.regValue .r8).toNat < 2 ^ 32 := hg.2.2.2.2.2.2.2.2.2.2.2.1 p
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ⟨by change (u.regValue .r8).toNat < 2 ^ 32; rw [hr8]; exact hlt,
        by change _ = (cmpSpec ((u.regValue .r8).setWidth 32) 3).CF; rw [hr8]; exact hcf,
        by change _ = (cmpSpec ((u.regValue .r8).setWidth 32) 3).ZF; rw [hr8]; exact hzf⟩, ?_⟩ <;>
      (intro e; exact absurd (hrip.symm.trans e) (by decide))
  · obtain ⟨_, hr8, hdest, hfall⟩ := step_405eec m sel p run
    by_cases he : u.RIP = 0x405ef2
    · obtain ⟨hlt, hcf, hzf⟩ := hg.2.2.2.2.2.2.2.2.2.2.2.2.1 p
      have hle : (s.regValue .r8).toNat ≤ (3 : BitVec 32).toNat := cmp32_falls_le hlt hcf hzf (hfall he)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        fun _ => by change (u.regValue .r8).toNat < 4; rw [hr8]; exact Nat.lt_of_le_of_lt hle (by decide)⟩ <;>
        (intro e; exact absurd (he.symm.trans e) (by decide))
    · rcases hdest with ht | hf
      · exact switchGuardedCtx_of_not_interior (by change u.RIP.toNat ∉ switchInteriorPCs; rw [ht]; decide)
      · exact (he hf).elim

/-! ### Backward switch-bound recovery from `PriorTransfers h` (used by `SelectedRunTransfer` & `run_census`) -/

def switchPath : GateJumpTable → InstructionPath
  | .mainOp => ⟨fun i => (#[0x400bcd, 0x400bd2, 0x400bd5, 0x400bd7] : Array (BitVec 64))[i]?.getD 0, 3⟩
  | .mainTag => ⟨fun i => (#[0x400bf1, 0x400bf9, 0x400bfc, 0x400c02] : Array (BitVec 64))[i]?.getD 0, 3⟩
  | .mainPhase => ⟨fun i => (#[0x400d17, 0x400d1b, 0x400d21] : Array (BitVec 64))[i]?.getD 0, 2⟩
  | .phase => ⟨fun i => (#[0x4011b4, 0x4011b7, 0x4011ba, 0x4011c0] : Array (BitVec 64))[i]?.getD 0, 3⟩
  | .panicFormat => ⟨fun i => (#[0x405ee4, 0x405ee8, 0x405eec, 0x405ef2] : Array (BitVec 64))[i]?.getD 0, 3⟩

set_option maxRecDepth 16384 in
private theorem switchPath_protected (j : GateJumpTable) : ProtectedInterior (switchPath j) := by
  cases j <;> (unfold ProtectedInterior; decide +kernel)

private theorem switchPath_single (j : GateJumpTable) :
    ∀ k : Fin (switchPath j).steps, ((switchPath j).pc (k.val + 1)).toNat ∉ ReleasePC.repeatString := by
  cases j <;> decide +kernel

private theorem switchPath_away (j : GateJumpTable) :
    ∀ k < (switchPath j).steps, (switchPath j).pc (k + 1) ≠ 0x400000 := by
  intro k hk
  exact (by cases j <;> decide +kernel :
    ∀ i : Fin (switchPath j).steps, (switchPath j).pc (i.val + 1) ≠ 0x400000) ⟨k, hk⟩

private theorem visible_reached_of_good (p : InstructionPath) {h s} (reach : Reached installed h s)
    (good : ∀ e ∈ h, ∀ j : Fin p.steps, parentAt e.after (p.pc (j.val + 1)) → p.arrival e j.val)
    (away : ∀ j < p.steps, p.pc (j + 1) ≠ 0x400000) {k} (bound : k ≤ p.steps)
    (atTarget : parentAt s (p.pc k)) :
    ∃ pre suffix, h = pre ++ suffix ∧ suffix.filterMap parentInstruction = (List.range k).map p.pc ∧
      ∀ e ∈ suffix, ∃ pc, parentAt e.before pc := by
  induction reach generalizing k with
  | boot ok loaded =>
    cases k with
    | zero => exact ⟨[], [], rfl, rfl, by simp⟩
    | succ j =>
      obtain ⟨ctx, found, ip⟩ := atTarget
      have start := (boot_machine (img := Img.image) rfl loaded).entry
      exact (away j (by omega) (ip.symm.trans (Control.bootContext start (boot_pid1_process loaded).2 _ found))).elim
  | @snoc h s d t es old step ih =>
    let e : Edge := ⟨s, d, t, es⟩
    have earlier : ∀ a ∈ h, ∀ j : Fin p.steps, parentAt a.after (p.pc (j.val + 1)) → p.arrival a j.val :=
      fun a mem => good a (List.mem_append_left _ mem)
    cases k with
    | zero => exact ⟨_, [], (List.append_nil _).symm, rfl, by simp⟩
    | succ j =>
      have now := good e (by simp [e]) ⟨j, by omega⟩ atTarget
      have attach {a b : List Edge} {pc} (prior : h = a ++ b) (before : parentAt s pc)
          (all : ∀ x ∈ b, ∃ y, parentAt x.before y) :
          h ++ [e] = a ++ (b ++ [e]) ∧ ∀ x ∈ b ++ [e], ∃ y, parentAt x.before y := by
        refine ⟨by rw [prior, List.append_assoc], ?_⟩
        intro x mem
        rcases List.mem_append.mp mem with inB | last
        · exact all x inB
        · cases List.mem_singleton.mp last
          exact ⟨pc, before⟩
      rcases now with ⟨quiet, before⟩ | ⟨ran, before⟩
      · obtain ⟨a, b, prior, pcs, vis⟩ := ih earlier bound before
        obtain ⟨eq, seen⟩ := attach prior before vis
        exact ⟨a, b ++ [e], eq, by simp [List.filterMap_append, quiet, pcs], seen⟩
      · obtain ⟨a, b, prior, pcs, vis⟩ := ih earlier (by omega : j ≤ p.steps) before
        obtain ⟨eq, seen⟩ := attach prior before vis
        exact ⟨a, b ++ [e], eq, by simp [List.filterMap_append, ran, pcs, List.range_succ], seen⟩

private theorem visible_history_of_prior {p : InstructionPath} {h s w}
    (past : PriorTransfers h) (inv : Invariant installed h s w)
    (clear : ProtectedInterior p)
    (single : ∀ j : Fin p.steps, (p.pc (j.val + 1)).toNat ∉ ReleasePC.repeatString)
    (away : ∀ j < p.steps, p.pc (j + 1) ≠ 0x400000)
    (atTarget : parentAt s (p.pc p.steps)) :
    ∃ pre suffix, h = pre ++ suffix ∧ suffix.filterMap parentInstruction = (List.range p.steps).map p.pc ∧
      ∀ e ∈ suffix, ∃ pc, parentAt e.before pc := by
  have noExc := past.noExceptional inv clear single
  apply visible_reached_of_good p inv.reached _ away (Nat.le_refl _) atTarget
  intro e mem j target
  apply Classical.byContradiction
  intro bad
  obtain ⟨pre, tail, rfl, _⟩ := List.eq_append_cons_of_mem mem
  obtain ⟨cursor, src⟩ := inv.prefix pre.length e (by simp)
  exact noExc ⟨pre, e, tail, cursor, rfl, by simpa using src, j, target, bad⟩

private theorem inv_after_split {h s w front e back} (inv : Invariant installed h s w)
    (split : h = front ++ e :: back) :
    ∃ c, Invariant installed (front ++ [e]) e.after c := by
  obtain ⟨_, path⟩ := last_segment (e := e) (split ▸ inv.reached)
  cases back with
  | nil =>
    cases path
    exact ⟨w, by simpa [split] using inv⟩
  | cons nxt rest =>
    have eqAfter : e.after = nxt.before := by cases path; rfl
    have hsplit : h = (front ++ [e]) ++ nxt :: rest := by simp [split]
    obtain ⟨v, arch⟩ := inv.prefix (front ++ [e]).length nxt (by simp [hsplit])
    have takeEq : h.take (front ++ [e]).length = front ++ [e] := by rw [hsplit, List.take_left]
    rw [eqAfter]
    exact ⟨v, takeEq ▸ arch⟩

/-- Across an idle edge segment in a reached history, `Control.scrubContext` is preserved. -/
private theorem idle_segment_keeps_scrub (visibleKept : Pid1VisibleKept)
    {h s w pre mid post} (machine : ∀ x ∈ h, MachineInv x.before) (inv : Invariant installed h s w)
    (hsplit : h = pre ++ mid ++ post)
    {st endSt : KernelState} (hpath : DispatcherPath st mid endSt)
    (hstart : ∀ e rest, mid = e :: rest → e.before = st)
    (hpre_inv : ∃ c, Invariant installed pre st c)
    (hq : ∀ e ∈ mid, parentInstruction e = none)
    {ctx : Machine.ThreadContext} (hsc : Control.scrubContext st = some ctx) :
    Control.scrubContext endSt = some ctx := by
  induction mid generalizing pre st with
  | nil =>
    cases hpath
    exact hsc
  | cons e rest ih =>
    rcases e with ⟨a, d, b, es⟩
    have ha : a = st := hstart ⟨a, d, b, es⟩ rest rfl
    subst ha
    cases hpath with
    | cons step _ restPath =>
      obtain ⟨c, invPre⟩ := hpre_inv
      have hscB : Control.scrubContext b = some ctx :=
        idle_keeps_scrub visibleKept invPre (machine ⟨a, d, b, es⟩ (by rw [hsplit]; simp)) step
          (hq ⟨a, d, b, es⟩ List.mem_cons_self) hsc
      have hsplit' : h = (pre ++ [⟨a, d, b, es⟩]) ++ rest ++ post := by
        simpa [List.append_assoc] using hsplit
      have hinvNext : ∃ c', Invariant installed (pre ++ [⟨a, d, b, es⟩]) b c' :=
        inv_after_split inv (by simpa [List.append_assoc] using hsplit)
      exact ih hsplit' restPath (fun _ _ he => by subst he; cases restPath; rfl) hinvNext
        (fun x hx => hq x (List.mem_cons_of_mem _ hx)) hscB

private theorem dispatcher_path_split {s t xs ys} (p : DispatcherPath s (xs ++ ys) t) :
    ∃ m, DispatcherPath s xs m ∧ DispatcherPath m ys t := by
  induction xs generalizing s with
  | nil => exact ⟨s, .nil, p⟩
  | cons e rest ih =>
    cases p with
    | cons st al pRest =>
      obtain ⟨m, p1, p2⟩ := ih pRest
      exact ⟨m, .cons st al p1, p2⟩

private theorem inv_at_split {h s w front e back} (inv : Invariant installed h s w)
    (split : h = front ++ e :: back) :
    ∃ c, Invariant installed front e.before c := by
  obtain ⟨c, arch⟩ := inv.prefix front.length e (by simp [split])
  exact ⟨c, by simpa [split] using arch⟩

private theorem parentInstr_source {e : Edge} {pc : BitVec 64}
    (h : parentInstruction e = some pc) :
    ∃ i, e.decision = .run i ∧ Control.selected e.before ∧ e.before.RIP = pc := by
  cases hd : e.decision <;> simp only [parentInstruction, hd] at h <;> try contradiction
  split at h
  · rename_i hrun
    exact ⟨_, rfl, by simpa [Control.selected] using hrun, Option.some.inj h⟩
  · cases h

private theorem ctx_of_selected_idle (visibleKept : Pid1VisibleKept)
    {h s w front e mid back} (machine : ∀ x ∈ h, MachineInv x.before) (inv : Invariant installed h s w)
    (hsplit : h = front ++ e :: (mid ++ back))
    (selAfter : Control.selected e.after)
    (hq : ∀ x ∈ mid, parentInstruction x = none)
    {endSt : KernelState} (hseg : DispatcherPath e.after mid endSt)
    (selEnd : Control.selected endSt) :
    Machine.ThreadContext.capture endSt = Machine.ThreadContext.capture e.after := by
  have hscStart : Control.scrubContext e.after = some (Machine.ThreadContext.capture e.after) :=
    Control.activeContext selAfter.1 selAfter.2
  have hscEnd : Control.scrubContext endSt = some (Machine.ThreadContext.capture e.after) :=
    idle_segment_keeps_scrub visibleKept machine inv
      (by simpa [List.append_assoc] using hsplit) hseg
      (fun _ _ he => by cases he; cases hseg; rfl)
      (inv_after_split inv hsplit) hq hscStart
  exact Option.some.inj ((Control.activeContext selEnd.1 selEnd.2).symm.trans hscEnd)

/-- Helper for the 4 three-step switches (`mainOp`, `mainTag`, `phase`, `panicFormat`). -/
private theorem bound_of_three_step (visibleKept : Pid1VisibleKept)
    {h s w} (machine : ∀ x ∈ h, MachineInv x.before) (past : PriorTransfers h) (inv : Invariant installed h s w)
    (active : Control.selected s) (j : GateJumpTable)
    (p0 p1 p2 p3 : BitVec 64)
    (hsteps : (switchPath j).steps = 3)
    (hpc3 : (switchPath j).pc 3 = p3)
    (hmap : (List.range 3).map (switchPath j).pc = [p0, p1, p2])
    (atPC : s.RIP = p3)
    (reg : Syntax.Reg) (k : BitVec 32)
    (h0 : ∀ {g t i u es}, Control.MachineControl g t → Control.selected t → t.RIP = p0 →
      Engine.step P t (.run i) = .next u es → Control.selected u ∧ (u.regValue reg).toNat < 2 ^ 32)
    (h1 : ∀ {g t i u es}, Control.MachineControl g t → Control.selected t → t.RIP = p1 →
      Engine.step P t (.run i) = .next u es →
      Control.selected u ∧ u.regValue reg = t.regValue reg ∧
      (StatusFlags.ofRFLAGS u.RFLAGS).CF = (cmpSpec ((t.regValue reg).setWidth 32) k).CF ∧
      (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec ((t.regValue reg).setWidth 32) k).ZF)
    (h2 : ∀ {g t i u es}, Control.MachineControl g t → Control.selected t → t.RIP = p2 →
      Engine.step P t (.run i) = .next u es →
      Control.selected u ∧ u.regValue reg = t.regValue reg ∧
      (u.RIP = p3 → condHolds 7 (StatusFlags.ofRFLAGS t.RFLAGS) = false)) :
    (s.regValue reg).toNat ≤ k.toNat := by
  have pos : parentAt s ((switchPath j).pc (switchPath j).steps) := by
    rw [hsteps, hpc3]
    exact ⟨_, Control.activeContext active.1 active.2, atPC⟩
  obtain ⟨pre, suffix, hEq, seq, _⟩ := visible_history_of_prior past inv
    (switchPath_protected j) (switchPath_single j) (switchPath_away j) pos
  rw [hsteps, hmap] at seq
  obtain ⟨i0, e0, r0, rfl, _, run0, seq0⟩ := List.filterMap_eq_cons_iff.mp seq
  obtain ⟨i1, e1, r1, rfl, q1, run1, seq1⟩ := List.filterMap_eq_cons_iff.mp seq0
  obtain ⟨i2, e2, i3, rfl, q2, run2, seq2⟩ := List.filterMap_eq_cons_iff.mp seq1
  have q3 : ∀ e ∈ i3, parentInstruction e = none := List.filterMap_eq_nil_iff.mp seq2
  have split0 : h = (pre ++ i0) ++ e0 :: (i1 ++ e1 :: (i2 ++ e2 :: i3)) := by rw [hEq]; simp
  have split1 : h = (pre ++ i0 ++ e0 :: i1) ++ e1 :: (i2 ++ e2 :: i3) := by rw [hEq]; simp
  have split2 : h = (pre ++ i0 ++ e0 :: i1 ++ e1 :: i2) ++ e2 :: i3 := by rw [hEq]; simp
  obtain ⟨j0, dec0, sel0, ip0⟩ := parentInstr_source run0
  obtain ⟨_, inv0⟩ := inv_at_split inv split0
  obtain ⟨st0, path0⟩ := last_segment (e := e0) (split0 ▸ inv.reached)
  obtain ⟨sel0', hlt0⟩ := h0 inv0.endpoint.refined.machine sel0 ip0 (dec0 ▸ st0)
  obtain ⟨mid1, seg1, rest1⟩ := dispatcher_path_split (xs := i1) path0
  have eqMid1 : e1.before = mid1 := by cases rest1; rfl
  obtain ⟨j1, dec1, sel1, ip1⟩ := parentInstr_source run1
  have cap1 : Machine.ThreadContext.capture e1.before = Machine.ThreadContext.capture e0.after :=
    ctx_of_selected_idle visibleKept machine inv split0 sel0' q1 (eqMid1 ▸ seg1) sel1
  obtain ⟨_, inv1⟩ := inv_at_split inv split1
  obtain ⟨st1, path1⟩ := last_segment (e := e1) (split1 ▸ inv.reached)
  obtain ⟨sel1', hreg1, hcf1, hzf1⟩ := h1 inv1.endpoint.refined.machine sel1 ip1 (dec1 ▸ st1)
  obtain ⟨mid2, seg2, rest2⟩ := dispatcher_path_split (xs := i2) path1
  have eqMid2 : e2.before = mid2 := by cases rest2; rfl
  obtain ⟨j2, dec2, sel2, ip2⟩ := parentInstr_source run2
  have cap2 : Machine.ThreadContext.capture e2.before = Machine.ThreadContext.capture e1.after :=
    ctx_of_selected_idle visibleKept machine inv split1 sel1' q2 (eqMid2 ▸ seg2) sel2
  obtain ⟨_, inv2⟩ := inv_at_split inv split2
  obtain ⟨st2, path2⟩ := last_segment (e := e2) (split2 ▸ inv.reached)
  obtain ⟨sel2', hreg2, hfall2⟩ := h2 inv2.endpoint.refined.machine sel2 ip2 (dec2 ▸ st2)
  have cap3 : Machine.ThreadContext.capture s = Machine.ThreadContext.capture e2.after :=
    ctx_of_selected_idle visibleKept machine inv (back := [])
      (by rw [List.append_nil]; exact split2) sel2' q3 path2 active
  have fall2 : e2.after.RIP = p3 :=
    (congrArg Machine.ThreadContext.RIP cap3).symm.trans atPC
  have hregS : s.regValue reg = e1.before.regValue reg := by
    have c3 : s.regValue reg = e2.after.regValue reg := congrArg (fun c => c.get reg) cap3
    have c2 : e2.before.regValue reg = e1.after.regValue reg := congrArg (fun c => c.get reg) cap2
    rw [c3, hreg2, c2, hreg1]
  have hlt1 : (e1.before.regValue reg).toNat < 2 ^ 32 := by
    have c1 : e1.before.regValue reg = e0.after.regValue reg := congrArg (fun c => c.get reg) cap1
    rw [c1]; exact hlt0
  have hfl2 : e2.before.RFLAGS = e1.after.RFLAGS := congrArg Machine.ThreadContext.RFLAGS cap2
  have hle := cmp32_falls_le hlt1 (hfl2 ▸ hcf1) (hfl2 ▸ hzf1) (hfall2 fall2)
  rw [hregS]
  exact hle

/-- The machine invariant at the source of every edge of an invariant's history, from a global
supplier. -/
theorem prefixMachine_of_reached (machine : ReachedMachineInv) {h s w}
    (inv : Invariant installed h s w) : ∀ x ∈ h, MachineInv x.before := by
  intro x member
  obtain ⟨front, back, split⟩ := List.append_of_mem member
  obtain ⟨_, invx⟩ := inv_at_split inv split
  exact machine invx

/-- Every indexed table jump in a history with `PriorTransfers h` has its table index strictly
below `j.count`, given the machine invariant at the source of each earlier edge (the archive of
the history induction supplies it; no global supplier). -/
theorem switch_bound_of_prior_local (visibleKept : Pid1VisibleKept)
    {h s w} (machine : ∀ x ∈ h, MachineInv x.before) (past : PriorTransfers h) (inv : Invariant installed h s w)
    (active : Control.selected s) (j : GateJumpTable) (atPC : s.RIP = j.pc) :
    (j.index s).toNat < j.count := by
  cases j with
  | mainOp =>
    have hle := bound_of_three_step visibleKept machine past inv active .mainOp
      0x400bcd 0x400bd2 0x400bd5 0x400bd7 rfl rfl rfl atPC .rax 5
      (fun m sel ip run => let r := step_400bcd m sel ip run; ⟨r.1, r.2.2⟩)
      (fun m sel ip run => let r := step_400bd2 m sel ip run; ⟨r.1, r.2.2⟩)
      (fun m sel ip run => let r := step_400bd5 m sel ip run; ⟨r.1, r.2.1, r.2.2.2⟩)
    change (s.regValue .rax).toNat < 6; exact Nat.lt_of_le_of_lt hle (by decide)
  | mainTag =>
    have hle := bound_of_three_step visibleKept machine past inv active .mainTag
      0x400bf1 0x400bf9 0x400bfc 0x400c02 rfl rfl rfl atPC .rax 4
      (fun m sel ip run => let r := step_400bf1 m sel ip run; ⟨r.1, r.2.2⟩)
      (fun m sel ip run => let r := step_400bf9 m sel ip run; ⟨r.1, r.2.2⟩)
      (fun m sel ip run => let r := step_400bfc m sel ip run; ⟨r.1, r.2.1, r.2.2.2⟩)
    change (s.regValue .rax).toNat < 5; exact Nat.lt_of_le_of_lt hle (by decide)
  | phase =>
    have hle := bound_of_three_step visibleKept machine past inv active .phase
      0x4011b4 0x4011b7 0x4011ba 0x4011c0 rfl rfl rfl atPC .rax 5
      (fun m sel ip run => let r := step_4011b4 m sel ip run; ⟨r.1, r.2.2⟩)
      (fun m sel ip run => let r := step_4011b7 m sel ip run; ⟨r.1, r.2.2⟩)
      (fun m sel ip run => let r := step_4011ba m sel ip run; ⟨r.1, r.2.1, r.2.2.2⟩)
    change (s.regValue .rax).toNat < 6; exact Nat.lt_of_le_of_lt hle (by decide)
  | panicFormat =>
    have hle := bound_of_three_step visibleKept machine past inv active .panicFormat
      0x405ee4 0x405ee8 0x405eec 0x405ef2 rfl rfl rfl atPC .r8 3
      (fun m sel ip run => let r := step_405ee4 m sel ip run; ⟨r.1, r.2.2⟩)
      (fun m sel ip run => let r := step_405ee8 m sel ip run; ⟨r.1, r.2.2⟩)
      (fun m sel ip run => let r := step_405eec m sel ip run; ⟨r.1, r.2.1, r.2.2.2⟩)
    change (s.regValue .r8).toNat < 4; exact Nat.lt_of_le_of_lt hle (by decide)
  | mainPhase =>
    have pos : parentAt s ((switchPath .mainPhase).pc (switchPath .mainPhase).steps) :=
      ⟨_, Control.activeContext active.1 active.2, atPC⟩
    obtain ⟨pre, suffix, hEq, seq, _⟩ := visible_history_of_prior past inv
      (switchPath_protected .mainPhase) (switchPath_single .mainPhase) (switchPath_away .mainPhase) pos
    change suffix.filterMap parentInstruction = [0x400d17, 0x400d1b] at seq
    obtain ⟨i0, e0, r0, rfl, _, run0, seq0⟩ := List.filterMap_eq_cons_iff.mp seq
    obtain ⟨i1, e1, i2, rfl, q1, run1, seq1⟩ := List.filterMap_eq_cons_iff.mp seq0
    have q2 : ∀ e ∈ i2, parentInstruction e = none := List.filterMap_eq_nil_iff.mp seq1
    have split0 : h = (pre ++ i0) ++ e0 :: (i1 ++ e1 :: i2) := by rw [hEq]; simp
    have split1 : h = (pre ++ i0 ++ e0 :: i1) ++ e1 :: i2 := by rw [hEq]; simp
    obtain ⟨j0, dec0, sel0, ip0⟩ := parentInstr_source run0
    obtain ⟨_, inv0⟩ := inv_at_split inv split0
    obtain ⟨st0, path0⟩ := last_segment (e := e0) (split0 ▸ inv.reached)
    obtain ⟨sel0', _, hrax0, hcf0, hzf0⟩ := step_400d17 inv0.endpoint.refined.machine sel0 ip0 (dec0 ▸ st0)
    obtain ⟨mid1, seg1, rest1⟩ := dispatcher_path_split (xs := i1) path0
    have eqMid1 : e1.before = mid1 := by cases rest1; rfl
    obtain ⟨j1, dec1, sel1, ip1⟩ := parentInstr_source run1
    have cap1 : Machine.ThreadContext.capture e1.before = Machine.ThreadContext.capture e0.after :=
      ctx_of_selected_idle visibleKept machine inv split0 sel0' q1 (eqMid1 ▸ seg1) sel1
    obtain ⟨_, inv1⟩ := inv_at_split inv split1
    obtain ⟨st1, path1⟩ := last_segment (e := e1) (split1 ▸ inv.reached)
    obtain ⟨sel1', hrax1, _, hfall1⟩ := step_400d1b inv1.endpoint.refined.machine sel1 ip1 (dec1 ▸ st1)
    have cap2 : Machine.ThreadContext.capture s = Machine.ThreadContext.capture e1.after :=
      ctx_of_selected_idle visibleKept machine inv (back := [])
        (by rw [List.append_nil]; exact split1) sel1' q2 path1 active
    have fall1 : e1.after.RIP = 0x400d21 :=
      (congrArg Machine.ThreadContext.RIP cap2).symm.trans atPC
    have hfl1 : e1.before.RFLAGS = e0.after.RFLAGS := congrArg Machine.ThreadContext.RFLAGS cap1
    have hle := cmp64_falls_le (hfl1 ▸ hcf0) (hfl1 ▸ hzf0) (hfall1 fall1)
    have hraxS : s.regValue .rax = e0.before.regValue .rax := by
      have c2 : s.regValue .rax = e1.after.regValue .rax := congrArg (fun c => c.get .rax) cap2
      have c1 : e1.before.regValue .rax = e0.after.regValue .rax := congrArg (fun c => c.get .rax) cap1
      rw [c2, hrax1, c1, hrax0]
    change (s.regValue .rax).toNat < 4
    rw [hraxS]; exact Nat.lt_of_le_of_lt hle (by decide)


/-- `switch_bound_of_prior_local` from a global machine supplier. -/
theorem switch_bound_of_prior (visibleKept : Pid1VisibleKept) (machine : ReachedMachineInv)
    {h s w} (past : PriorTransfers h) (inv : Invariant installed h s w)
    (active : Control.selected s) (j : GateJumpTable) (atPC : s.RIP = j.pc) :
    (j.index s).toNat < j.count :=
  switch_bound_of_prior_local visibleKept (prefixMachine_of_reached machine inv) past inv active j atPC
end ProvableZdr.Gate.Proof.Census
