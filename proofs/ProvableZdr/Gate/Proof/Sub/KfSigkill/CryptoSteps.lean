import ProvableZdr.Gate.Census.Rows.F4011a0P00
import ProvableZdr.Gate.Census.Rows.F4011a0P01
import ProvableZdr.Gate.Census.Rows.F4011a0P03
import ProvableZdr.Gate.Census.Rows.F4011a0P04
import ProvableZdr.Gate.Census.Rows.F4011a0P08
import ProvableZdr.Gate.Census.Rows.F4011a0P09
import ProvableZdr.Gate.Census.Rows.F4011a0P10
import ProvableZdr.Gate.Census.Rows.F4011a0P12
import ProvableZdr.Gate.Census.Rows.F4011a0P13
import ProvableZdr.Gate.Census.Rows.F4011a0P14
import ProvableZdr.Gate.Census.Rows.F4011a0P15
import ProvableZdr.Gate.Census.Rows.F4011a0P16
import ProvableZdr.Gate.Census.Rows.F406580
import ProvableZdr.Gate.Census.SwitchBounds
import ProvableZdr.Gate.Census.R12Steps
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept
import ProvableZdr.Gate.Proof.Sub.KfSigkill.CryptoHistory

/-! # Single-instruction facts for the crypto CALL output registers

For `Sub.Pid1Stack.cryptoOutputRegisters` (rows in `CryptoRows.lean`):
* `val_<pc>`: the register an anchor (or a CALL's predecessor) writes, from the census row of
  that PC (`GateEffectSite.step`);
* `keep_<pc>_<reg>`: a register a CALL's predecessor keeps;
* `cmp_401212`/`cmp_40133a` and `jae_401219`/`jae_401341`: the two bounds checks;
* `ctx_of_pred`: PID 1 selected at a PC whose only measured predecessor is `pred` has the
  context its last step at `pred` produced (backward recovery through the history, helpers
  copied from `Kept.R14Steps`, which copies them from `Census.SwitchBounds`).

The predecessor proof reads the machine invariants and the transfer classification from the
current and earlier parts of the history. -/

namespace ProvableZdr.Gate.Proof.KfSigkill.CryptoSteps

section Steps
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift CallSetup Census

/-! ### Copied register-only step helpers -/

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

/-- `jcc rel32` with both directions of the condition: the taken exit needs it to hold, the
fallthrough needs it to fail. -/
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
      (u.RIP = target → condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = true) ∧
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
  refine ⟨selU, fun r => ?_, ?_, fun htaken => ?_, fun hfall => ?_⟩
  · have g := holds.agrees.agree (.reg (BitVec.ofNat 5 r.fin.val)) (by simp [jccEffect]) rfl
    cases r <;> exact g
  · cases hcc : condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) <;> simp [hcc] at dest <;> simp [dest]
  · cases hcc : condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) with
    | true => rfl
    | false =>
      rw [hcc] at dest
      exact (hne (htaken.symm.trans dest)).elim
  · cases hcc : condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) with
    | false => rfl
    | true =>
      rw [hcc] at dest
      exact (hne (dest.symm.trans hfall)).elim

/-! ### Census-row steps -/

theorem selected_of_site {h s i u es} (row : GateEffectSite) (m : Control.MachineControl h s)
    (sel : Control.selected s) (ip : s.RIP = row.pc) (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u := by
  have ext := (row.step m sel ip run).2
  unfold Control.selected at sel ⊢
  rw [ext]
  exact sel

theorem selected_of_fast {h s i u es} (row : FastEffectSite) (m : Control.MachineControl h s)
    (sel : Control.selected s) (ip : s.RIP = row.pc) (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u := by
  obtain ⟨b, ext⟩ := (row.step m sel ip run).2
  unfold Control.selected at sel ⊢
  rw [ext]
  exact sel

theorem sel_401212 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x401212) (run : Engine.step P s (.run i) = .next u es) : Control.selected u :=
  selected_of_site F4011a0P00.row401212 m sel ip run

theorem sel_401253 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x401253) (run : Engine.step P s (.run i) = .next u es) : Control.selected u :=
  selected_of_site F4011a0P00.row401253 m sel ip run

theorem sel_401312 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x401312) (run : Engine.step P s (.run i) = .next u es) : Control.selected u :=
  selected_of_site F4011a0P00.row401312 m sel ip run

theorem sel_40133a {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x40133a) (run : Engine.step P s (.run i) = .next u es) : Control.selected u :=
  selected_of_site F4011a0P00.row40133a m sel ip run

theorem sel_401395 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x401395) (run : Engine.step P s (.run i) = .next u es) : Control.selected u :=
  selected_of_site F4011a0P00.row401395 m sel ip run

theorem sel_401913 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x401913) (run : Engine.step P s (.run i) = .next u es) : Control.selected u :=
  selected_of_fast F4011a0P01.row401913 m sel ip run

theorem sel_401ef4 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x401ef4) (run : Engine.step P s (.run i) = .next u es) : Control.selected u :=
  selected_of_fast F4011a0P03.row401ef4 m sel ip run

theorem sel_402281 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x402281) (run : Engine.step P s (.run i) = .next u es) : Control.selected u :=
  selected_of_fast F4011a0P04.row402281 m sel ip run

theorem sel_402640 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x402640) (run : Engine.step P s (.run i) = .next u es) : Control.selected u :=
  selected_of_fast F4011a0P04.row402640 m sel ip run

theorem sel_4034eb {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x4034eb) (run : Engine.step P s (.run i) = .next u es) : Control.selected u :=
  selected_of_fast F4011a0P08.row4034eb m sel ip run

theorem sel_4035f0 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x4035f0) (run : Engine.step P s (.run i) = .next u es) : Control.selected u :=
  selected_of_fast F4011a0P09.row4035f0 m sel ip run

theorem sel_403fa9 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x403fa9) (run : Engine.step P s (.run i) = .next u es) : Control.selected u :=
  selected_of_fast F4011a0P12.row403fa9 m sel ip run

theorem sel_40413a {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x40413a) (run : Engine.step P s (.run i) = .next u es) : Control.selected u :=
  selected_of_fast F4011a0P12.row40413a m sel ip run

theorem sel_4042d4 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x4042d4) (run : Engine.step P s (.run i) = .next u es) : Control.selected u :=
  selected_of_fast F4011a0P12.row4042d4 m sel ip run

theorem sel_4043d5 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x4043d5) (run : Engine.step P s (.run i) = .next u es) : Control.selected u :=
  selected_of_fast F4011a0P13.row4043d5 m sel ip run

theorem sel_404845 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x404845) (run : Engine.step P s (.run i) = .next u es) : Control.selected u :=
  selected_of_fast F4011a0P14.row404845 m sel ip run

theorem sel_404a0f {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x404a0f) (run : Engine.step P s (.run i) = .next u es) : Control.selected u :=
  selected_of_fast F4011a0P14.row404a0f m sel ip run

theorem sel_404d4a {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x404d4a) (run : Engine.step P s (.run i) = .next u es) : Control.selected u :=
  selected_of_fast F4011a0P15.row404d4a m sel ip run

theorem sel_404f13 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x404f13) (run : Engine.step P s (.run i) = .next u es) : Control.selected u :=
  selected_of_fast F4011a0P16.row404f13 m sel ip run

theorem sel_4051b3 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x4051b3) (run : Engine.step P s (.run i) = .next u es) : Control.selected u :=
  selected_of_fast F4011a0P16.row4051b3 m sel ip run

theorem sel_40659c {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x40659c) (run : Engine.step P s (.run i) = .next u es) : Control.selected u :=
  selected_of_site F406580.row40659c m sel ip run

theorem val_40122f {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x40122f) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r14 = s.regValue .rbx + 0x3088 :=
  (F4011a0P00.row40122f.step m sel ip run).1.writes

theorem val_40136d {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x40136d) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r14 = s.regValue .rbx + 0x3080 :=
  (F4011a0P00.row40136d.step m sel ip run).1.writes

theorem val_4012e0 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x4012e0) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r8 = s.regValue .rbx + 0x1030a9 :=
  (F4011a0P00.row4012e0.step m sel ip run).1.writes

theorem val_404d37 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x404d37) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r8 = s.regValue .rsp + 0x160 :=
  (F4011a0P15.row404d37.step m sel ip run).1.writes

theorem val_40190b {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x40190b) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .rcx = s.regValue .rsp + 0x1e0 :=
  (F4011a0P01.row40190b.step m sel ip run).1.writes

theorem val_401ee1 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x401ee1) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .rcx = s.regValue .rsp + 0x1e0 :=
  (F4011a0P03.row401ee1.step m sel ip run).1.writes

theorem val_40226e {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x40226e) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .rcx = s.regValue .rsp + 0x1e0 :=
  (F4011a0P04.row40226e.step m sel ip run).1.writes

theorem val_40262a {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x40262a) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r15 = s.regValue .rsp + 0x1e0 :=
  (F4011a0P04.row40262a.step m sel ip run).1.writes

theorem val_4034d9 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x4034d9) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r14 = s.regValue .rsp + 0x140 :=
  (F4011a0P08.row4034d9.step m sel ip run).1.writes

theorem val_403f9a {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x403f9a) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r9 = s.regValue .rsp + 0x140 :=
  (F4011a0P12.row403f9a.step m sel ip run).1.writes

theorem val_40412b {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x40412b) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r9 = s.regValue .rsp + 0x140 :=
  (F4011a0P12.row40412b.step m sel ip run).1.writes

theorem val_4042c1 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x4042c1) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r14 = s.regValue .rsp + 0x140 :=
  (F4011a0P12.row4042c1.step m sel ip run).1.writes

theorem val_4035e1 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x4035e1) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r8 = s.regValue .rsp + 0x20 :=
  (F4011a0P09.row4035e1.step m sel ip run).1.writes

theorem val_404836 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x404836) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r8 = s.regValue .rsp + 0x20 :=
  (F4011a0P14.row404836.step m sel ip run).1.writes

theorem val_404a00 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x404a00) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r8 = s.regValue .rsp + 0x20 :=
  (F4011a0P14.row404a00.step m sel ip run).1.writes

theorem val_4043c0 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x4043c0) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r14 = s.regValue .rsp + 0x20 :=
  (F4011a0P13.row4043c0.step m sel ip run).1.writes

theorem val_404f01 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x404f01) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r8 = s.regValue .rsp + 0xf8 :=
  (F4011a0P16.row404f01.step m sel ip run).1.writes

theorem val_4051a1 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x4051a1) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r8 = s.regValue .rsp + 0xf8 :=
  (F4011a0P16.row4051a1.step m sel ip run).1.writes

theorem val_401250 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x401250) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r8 = s.regValue .r14 :=
  (F4011a0P00.row401250.step m sel ip run).1.writes

theorem val_401392 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x401392) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r8 = s.regValue .r14 :=
  (F4011a0P00.row401392.step m sel ip run).1.writes

theorem val_401383 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x401383) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r9 = s.regValue .rcx :=
  (F4011a0P00.row401383.step m sel ip run).1.writes

theorem val_40263d {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x40263d) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .rcx = s.regValue .r15 :=
  (F4011a0P04.row40263d.step m sel ip run).1.writes

theorem val_403ae9 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x403ae9) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r8 = s.regValue .r15 :=
  (F4011a0P10.row403ae9.step m sel ip run).1.writes

theorem val_404d44 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x404d44) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r9 = 0x20 :=
  (F4011a0P15.row404d44.step m sel ip run).1.writes

theorem val_4018f5 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x4018f5) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r8 = 0x49 :=
  (F4011a0P01.row4018f5.step m sel ip run).1.writes

theorem val_401eee {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x401eee) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r8 = 0x49 :=
  (F4011a0P03.row401eee.step m sel ip run).1.writes

theorem val_40227b {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x40227b) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r8 = 0x49 :=
  (F4011a0P04.row40227b.step m sel ip run).1.writes

theorem val_402637 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x402637) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r8 = 0x49 :=
  (F4011a0P04.row402637.step m sel ip run).1.writes

theorem val_4043cf {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x4043cf) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r9 = 0x10 :=
  (F4011a0P13.row4043cf.step m sel ip run).1.writes

theorem val_401253 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x401253) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r9 = s.regValue .r15 :=
  (F4011a0P00.row401253.step m sel ip run).1.writes

theorem val_4034eb {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x4034eb) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r9 = s.regValue .r14 :=
  (F4011a0P08.row4034eb.step m sel ip run).1.writes

theorem val_4042d4 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x4042d4) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r9 = s.regValue .r14 :=
  (F4011a0P12.row4042d4.step m sel ip run).1.writes

theorem val_4035f0 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x4035f0) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r9 = 0x20 :=
  (F4011a0P09.row4035f0.step m sel ip run).1.writes

theorem val_404845 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x404845) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r9 = 0xc :=
  (F4011a0P14.row404845.step m sel ip run).1.writes

theorem val_404a0f {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x404a0f) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r9 = 0x20 :=
  (F4011a0P14.row404a0f.step m sel ip run).1.writes

theorem val_4043d5 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x4043d5) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r8 = s.regValue .r14 :=
  (F4011a0P13.row4043d5.step m sel ip run).1.writes

theorem val_404f13 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x404f13) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r9 = 0x10 :=
  (F4011a0P16.row404f13.step m sel ip run).1.writes

theorem val_4051b3 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x4051b3) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r9 = 0x10 :=
  (F4011a0P16.row4051b3.step m sel ip run).1.writes

theorem keep_401253_r8 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x401253) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r8 = s.regValue .r8 :=
  (F4011a0P00.row401253.step m sel ip run).1.agrees.agree (.reg 8)
    (by simp [F4011a0P00.row401253, GateEffectSite.ofModels] <;> decide) rfl

theorem keep_401395_r8 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x401395) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r8 = s.regValue .r8 :=
  (F4011a0P00.row401395.step m sel ip run).1.agrees.agree (.reg 8)
    (by simp [F4011a0P00.row401395, GateEffectSite.ofModels] <;> decide) rfl

theorem keep_401395_r9 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x401395) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r9 = s.regValue .r9 :=
  (F4011a0P00.row401395.step m sel ip run).1.agrees.agree (.reg 9)
    (by simp [F4011a0P00.row401395, GateEffectSite.ofModels] <;> decide) rfl

theorem keep_401312_r8 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x401312) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r8 = s.regValue .r8 :=
  (F4011a0P00.row401312.step m sel ip run).1.agrees.agree (.reg 8)
    (by simp [F4011a0P00.row401312, GateEffectSite.ofModels] <;> decide) rfl

theorem keep_404d4a_r8 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x404d4a) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r8 = s.regValue .r8 :=
  (F4011a0P15.row404d4a.step m sel ip run).1.agrees.agree (.reg 8)
    (by simp [F4011a0P15.row404d4a, FastEffectSite.ofReg] <;> decide) rfl

theorem keep_404d4a_r9 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x404d4a) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r9 = s.regValue .r9 :=
  (F4011a0P15.row404d4a.step m sel ip run).1.agrees.agree (.reg 9)
    (by simp [F4011a0P15.row404d4a, FastEffectSite.ofReg] <;> decide) rfl

theorem keep_401913_rcx {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x401913) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .rcx = s.regValue .rcx :=
  (F4011a0P01.row401913.step m sel ip run).1.agrees.agree (.reg 1)
    (by simp [F4011a0P01.row401913, FastEffectSite.ofReg] <;> decide) rfl

theorem keep_401913_r8 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x401913) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r8 = s.regValue .r8 :=
  (F4011a0P01.row401913.step m sel ip run).1.agrees.agree (.reg 8)
    (by simp [F4011a0P01.row401913, FastEffectSite.ofReg] <;> decide) rfl

theorem keep_401ef4_rcx {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x401ef4) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .rcx = s.regValue .rcx :=
  (F4011a0P03.row401ef4.step m sel ip run).1.agrees.agree (.reg 1)
    (by simp [F4011a0P03.row401ef4, FastEffectSite.ofReg] <;> decide) rfl

theorem keep_401ef4_r8 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x401ef4) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r8 = s.regValue .r8 :=
  (F4011a0P03.row401ef4.step m sel ip run).1.agrees.agree (.reg 8)
    (by simp [F4011a0P03.row401ef4, FastEffectSite.ofReg] <;> decide) rfl

theorem keep_402281_rcx {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x402281) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .rcx = s.regValue .rcx :=
  (F4011a0P04.row402281.step m sel ip run).1.agrees.agree (.reg 1)
    (by simp [F4011a0P04.row402281, FastEffectSite.ofReg] <;> decide) rfl

theorem keep_402281_r8 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x402281) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r8 = s.regValue .r8 :=
  (F4011a0P04.row402281.step m sel ip run).1.agrees.agree (.reg 8)
    (by simp [F4011a0P04.row402281, FastEffectSite.ofReg] <;> decide) rfl

theorem keep_402640_rcx {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x402640) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .rcx = s.regValue .rcx :=
  (F4011a0P04.row402640.step m sel ip run).1.agrees.agree (.reg 1)
    (by simp [F4011a0P04.row402640, FastEffectSite.ofReg] <;> decide) rfl

theorem keep_402640_r8 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x402640) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r8 = s.regValue .r8 :=
  (F4011a0P04.row402640.step m sel ip run).1.agrees.agree (.reg 8)
    (by simp [F4011a0P04.row402640, FastEffectSite.ofReg] <;> decide) rfl

theorem keep_403fa9_r9 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x403fa9) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r9 = s.regValue .r9 :=
  (F4011a0P12.row403fa9.step m sel ip run).1.agrees.agree (.reg 9)
    (by simp [F4011a0P12.row403fa9, FastEffectSite.ofReg] <;> decide) rfl

theorem keep_40413a_r9 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x40413a) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r9 = s.regValue .r9 :=
  (F4011a0P12.row40413a.step m sel ip run).1.agrees.agree (.reg 9)
    (by simp [F4011a0P12.row40413a, FastEffectSite.ofReg] <;> decide) rfl

theorem keep_4035f0_r8 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x4035f0) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r8 = s.regValue .r8 :=
  (F4011a0P09.row4035f0.step m sel ip run).1.agrees.agree (.reg 8)
    (by simp [F4011a0P09.row4035f0, FastEffectSite.ofReg] <;> decide) rfl

theorem keep_404845_r8 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x404845) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r8 = s.regValue .r8 :=
  (F4011a0P14.row404845.step m sel ip run).1.agrees.agree (.reg 8)
    (by simp [F4011a0P14.row404845, FastEffectSite.ofReg] <;> decide) rfl

theorem keep_404a0f_r8 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x404a0f) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r8 = s.regValue .r8 :=
  (F4011a0P14.row404a0f.step m sel ip run).1.agrees.agree (.reg 8)
    (by simp [F4011a0P14.row404a0f, FastEffectSite.ofReg] <;> decide) rfl

theorem keep_4043d5_r9 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x4043d5) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r9 = s.regValue .r9 :=
  (F4011a0P13.row4043d5.step m sel ip run).1.agrees.agree (.reg 9)
    (by simp [F4011a0P13.row4043d5, FastEffectSite.ofReg] <;> decide) rfl

theorem keep_404f13_r8 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x404f13) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r8 = s.regValue .r8 :=
  (F4011a0P16.row404f13.step m sel ip run).1.agrees.agree (.reg 8)
    (by simp [F4011a0P16.row404f13, FastEffectSite.ofReg] <;> decide) rfl

theorem keep_4051b3_r8 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x4051b3) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r8 = s.regValue .r8 :=
  (F4011a0P16.row4051b3.step m sel ip run).1.agrees.agree (.reg 8)
    (by simp [F4011a0P16.row4051b3, FastEffectSite.ofReg] <;> decide) rfl

theorem keep_40659c_r8 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x40659c) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r8 = s.regValue .r8 :=
  (F406580.row40659c.step m sel ip run).1.agrees.agree (.reg 8)
    (by simp [F406580.row40659c, GateEffectSite.ofModels] <;> decide) rfl

theorem cmp_401212 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x401212) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r15 = s.regValue .r15 ∧
      (StatusFlags.ofRFLAGS u.RFLAGS).CF = (cmpSpec (s.regValue .r15) 0x100009).CF :=
  have holds := (F4011a0P00.row401212.step m sel ip run).1
  ⟨holds.agrees.agree (.reg 15) (by simp [F4011a0P00.row401212, GateEffectSite.ofModels] <;> decide) rfl,
    holds.flags.1⟩

theorem cmp_40133a {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x40133a) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .rcx = s.regValue .rcx ∧
      (StatusFlags.ofRFLAGS u.RFLAGS).CF = (cmpSpec (s.regValue .rcx) 0x100011).CF :=
  have holds := (F4011a0P00.row40133a.step m sel ip run).1
  ⟨holds.agrees.agree (.reg 1) (by simp [F4011a0P00.row40133a, GateEffectSite.ofModels] <;> decide) rfl,
    holds.flags.1⟩

theorem jae_401219 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x401219) (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ (∀ r, u.regValue r = s.regValue r) ∧ (u.RIP = 0x405713 ∨ u.RIP = 0x40121f) ∧
      (u.RIP = 0x40121f → (StatusFlags.ofRFLAGS s.RFLAGS).CF = true) := by
  obtain ⟨selU, hregs, hdest, _, hfall⟩ := jcc32_reg_step (target := 0x405713) 3 0x44f4 m sel ip run
    (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x1219 6 <;> decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨selU, hregs, hdest, fun e => ?_⟩
  have f := hfall e
  rw [condHolds_3, Bool.not_eq_false'] at f
  exact f

theorem jae_401341 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x401341) (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ (∀ r, u.regValue r = s.regValue r) ∧ (u.RIP = 0x405725 ∨ u.RIP = 0x401347) ∧
      (u.RIP = 0x401347 → (StatusFlags.ofRFLAGS s.RFLAGS).CF = true) := by
  obtain ⟨selU, hregs, hdest, _, hfall⟩ := jcc32_reg_step (target := 0x405725) 3 0x43de m sel ip run
    (by decide +kernel)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x1341 6 <;> decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨selU, hregs, hdest, fun e => ?_⟩
  have f := hfall e
  rw [condHolds_3, Bool.not_eq_false'] at f
  exact f

/-- CF of a 64-bit `cmp` is the unsigned less-than. -/
theorem cmp64_cf (x k : BitVec 64) : (cmpSpec x k).CF = decide (x.toNat < k.toNat) := rfl

end Steps

/-! ### Backward recovery through the history -/

section History
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift CallSetup Census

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


/-- The one-step path `[pred, pc]`. -/
def predPath (pred pc : BitVec 64) : InstructionPath :=
  ⟨fun i => (#[pred, pc] : Array (BitVec 64))[i]?.getD 0, 1⟩

variable {F : List Edge → KernelState → Prop} [CryptoHistory F]

/-- PID 1 selected at `pc`, whose only measured predecessor is `pred`: its last own step ran at
`pred`, and its context is the one that step produced. -/
theorem ctx_of_pred {h s w} (inv : Invariant installed h s w) (src : F h s)
    (active : Control.selected s) {pred pc : BitVec 64} (ip : s.RIP = pc)
    (clear : ProtectedInterior (predPath pred pc))
    (single : pc.toNat ∉ ReleasePC.repeatString) (away : pc ≠ 0x400000) :
    ∃ pre e0 mid c i, h = pre ++ e0 :: mid ∧ Invariant installed pre e0.before c ∧
      F pre e0.before ∧ e0.decision = .run i ∧
      Engine.step P e0.before (.run i) = .next e0.after e0.events ∧
      Control.selected e0.before ∧ e0.before.RIP = pred ∧
      (Control.selected e0.after → Machine.ThreadContext.capture s = Machine.ThreadContext.capture e0.after) := by
  have machine := CryptoHistory.machines src
  have past : PriorTransfers h := CryptoHistory.transfers src
  have pos : parentAt s ((predPath pred pc).pc (predPath pred pc).steps) :=
    ⟨_, Control.activeContext active.1 active.2, ip⟩
  obtain ⟨pre, suffix, hEq, seq, _⟩ := visible_history_of_prior past inv clear
    (fun j => by cases j using Fin.cases with
      | zero => exact single
      | succ j => exact j.elim0)
    (fun j hj => by
      obtain rfl : j = 0 := by change j < 1 at hj; omega
      exact away) pos
  change suffix.filterMap parentInstruction = [pred] at seq
  obtain ⟨i0, e0, i1, rfl, _, run0, seq0⟩ := List.filterMap_eq_cons_iff.mp seq
  have q1 : ∀ e ∈ i1, parentInstruction e = none := List.filterMap_eq_nil_iff.mp seq0
  have split0 : h = (pre ++ i0) ++ e0 :: i1 := by rw [hEq]; simp
  obtain ⟨j0, dec0, sel0, ip0⟩ := parentInstr_source run0
  obtain ⟨c, inv0⟩ := inv_at_split inv split0
  obtain ⟨st0, path0⟩ := last_segment (e := e0) (split0 ▸ inv.reached)
  refine ⟨pre ++ i0, e0, i1, c, j0, split0, inv0, CryptoHistory.earlier src split0, dec0, dec0 ▸ st0,
    sel0, ip0, fun sel0' => ?_⟩
  exact ctx_of_selected_idle Receive.pid1VisibleKept_closed machine inv (back := [])
    (by rw [List.append_nil]; exact split0) sel0' q1 path0 active

set_option maxRecDepth 16384 in
theorem path_401219 : ProtectedInterior (predPath 0x401212 0x401219) := by
  unfold ProtectedInterior; decide +kernel

set_option maxRecDepth 16384 in
theorem path_401341 : ProtectedInterior (predPath 0x40133a 0x401341) := by
  unfold ProtectedInterior; decide +kernel

set_option maxRecDepth 16384 in
theorem path_401256 : ProtectedInterior (predPath 0x401253 0x401256) := by
  unfold ProtectedInterior; decide +kernel

set_option maxRecDepth 16384 in
theorem path_401398 : ProtectedInterior (predPath 0x401395 0x401398) := by
  unfold ProtectedInterior; decide +kernel

set_option maxRecDepth 16384 in
theorem path_401319 : ProtectedInterior (predPath 0x401312 0x401319) := by
  unfold ProtectedInterior; decide +kernel

set_option maxRecDepth 16384 in
theorem path_404d4c : ProtectedInterior (predPath 0x404d4a 0x404d4c) := by
  unfold ProtectedInterior; decide +kernel

set_option maxRecDepth 16384 in
theorem path_40191a : ProtectedInterior (predPath 0x401913 0x40191a) := by
  unfold ProtectedInterior; decide +kernel

set_option maxRecDepth 16384 in
theorem path_401efb : ProtectedInterior (predPath 0x401ef4 0x401efb) := by
  unfold ProtectedInterior; decide +kernel

set_option maxRecDepth 16384 in
theorem path_402288 : ProtectedInterior (predPath 0x402281 0x402288) := by
  unfold ProtectedInterior; decide +kernel

set_option maxRecDepth 16384 in
theorem path_402647 : ProtectedInterior (predPath 0x402640 0x402647) := by
  unfold ProtectedInterior; decide +kernel

set_option maxRecDepth 16384 in
theorem path_4034ee : ProtectedInterior (predPath 0x4034eb 0x4034ee) := by
  unfold ProtectedInterior; decide +kernel

set_option maxRecDepth 16384 in
theorem path_403fac : ProtectedInterior (predPath 0x403fa9 0x403fac) := by
  unfold ProtectedInterior; decide +kernel

set_option maxRecDepth 16384 in
theorem path_40413d : ProtectedInterior (predPath 0x40413a 0x40413d) := by
  unfold ProtectedInterior; decide +kernel

set_option maxRecDepth 16384 in
theorem path_4042d7 : ProtectedInterior (predPath 0x4042d4 0x4042d7) := by
  unfold ProtectedInterior; decide +kernel

set_option maxRecDepth 16384 in
theorem path_4035f6 : ProtectedInterior (predPath 0x4035f0 0x4035f6) := by
  unfold ProtectedInterior; decide +kernel

set_option maxRecDepth 16384 in
theorem path_40484b : ProtectedInterior (predPath 0x404845 0x40484b) := by
  unfold ProtectedInterior; decide +kernel

set_option maxRecDepth 16384 in
theorem path_404a15 : ProtectedInterior (predPath 0x404a0f 0x404a15) := by
  unfold ProtectedInterior; decide +kernel

set_option maxRecDepth 16384 in
theorem path_4043d8 : ProtectedInterior (predPath 0x4043d5 0x4043d8) := by
  unfold ProtectedInterior; decide +kernel

set_option maxRecDepth 16384 in
theorem path_404f19 : ProtectedInterior (predPath 0x404f13 0x404f19) := by
  unfold ProtectedInterior; decide +kernel

set_option maxRecDepth 16384 in
theorem path_4051b9 : ProtectedInterior (predPath 0x4051b3 0x4051b9) := by
  unfold ProtectedInterior; decide +kernel

set_option maxRecDepth 16384 in
theorem path_40659f : ProtectedInterior (predPath 0x40659c 0x40659f) := by
  unfold ProtectedInterior; decide +kernel

end History

end ProvableZdr.Gate.Proof.KfSigkill.CryptoSteps
