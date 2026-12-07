import ProvableZdr.Gate.Contracts.Cleanup.FlagBranch

/-! # The launch's result tests and branches (`SleepWindow` code half)

PID 1's steps at the measured tests of a returned `rax` and the branches after them, in the
launch after the fork:

* the fork: `test rax,rax` at 0x4037aa, `js 0x403a61` at 0x4037ad, `je 0x404444` at 0x4037b3;
* the three closes: `test rax,rax` at 0x4037de / 0x403802 / 0x403826 and `js 0x4057d3` at
  0x4037e1 / 0x403805 / 0x403829;
* the sleep loop: `cmp rax,-4` at 0x40384e and `je 0x40383f` at 0x403852.

`test_step`: from an accepted step at a test, the next PC and the flags of the tested `rax`.
`branch_step`: from an accepted step at a branch, the flags are kept and the next PC is the
target exactly when the condition holds on them.

Adapted from Contracts/Cleanup/RetryBranch.lean:9-90 (`Check`, `check_effect`, `compare_zero`,
`condition`) and Contracts/Cleanup/FlagBranch.lean:13-47 (`Jump`, `jump_run`). -/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift

/-! ## Tests -/

/-- The tests of a returned `rax`. -/
inductive Test | fork | close1 | close2 | close3 | sleep deriving DecidableEq

def Test.pc : Test → BitVec 64
  | .fork => 0x4037aa | .close1 => 0x4037de | .close2 => 0x403802 | .close3 => 0x403826
  | .sleep => 0x40384e

def Test.bytes : Test → List UInt8
  | .sleep => 0x48 :: 0x83 :: 0xf8 :: immBytes 8 0xfc
  | _ => [0x48, 0x85, 0xc0]

def Test.eff : Test → KernelState → X86Proofs.Effect
  | .sleep => cmpR64Imm8Effect 0x40384e 0 0xfc
  | k => testR64R64Effect k.pc 0 0

/-- The PC after the test: its branch. -/
def Test.next : Test → BitVec 64
  | .fork => 0x4037ad | .close1 => 0x4037e1 | .close2 => 0x403805 | .close3 => 0x403829
  | .sleep => 0x403852

/-- The flags a test leaves for the tested value `v`. -/
def Test.Flags : Test → BitVec 64 → StatusFlags → Prop
  | .sleep, v, f => f.ZF = (v == -4)
  | _, v, f => f.SF = v.msb ∧ f.ZF = (v == 0)

private theorem test_code (k : Test) : ∀ x ∈ codeRange k.pc k.bytes, x ∈ Img.code := by
  apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections])
    (k.pc.toNat - 0x400000) k.bytes.length
  all_goals cases k <;> decide +kernel

private theorem test_effect (k : Test) (i : StepInputs) : StepEffectAt i.tsc i.pageFaultPresent
    (fun s => s.RIP = k.pc) (codeRange k.pc k.bytes) k.eff := by
  cases k <;> first
    | exact StepEffectAt.of_model (test_r64_r64_effect_step _ 0x48 0xc0 (by decide) (by decide)) _ _
    | exact StepEffectAt.of_model (cmp_r64_imm8_effect_step 0x40384e 0x48 0xf8 0xfc (by decide) (by decide) (by decide)) _ _

private theorem test_exact (k : Test) (i : StepInputs) : StepExactAt i.tsc i.pageFaultPresent
    (fun s => s.RIP = k.pc) (codeRange k.pc k.bytes) k.eff := by
  cases k <;> first
    | exact StepExactAt.of_model (test_r64_r64_effect_exact _ 0x48 0xc0 (by decide) (by decide)) _ _
    | exact StepExactAt.of_model (cmp_r64_imm8_effect_exact 0x40384e 0x48 0xf8 0xfc (by decide) (by decide) (by decide)) _ _

private abbrev rax : Operand 64 := .reg 0

private theorem compare_zero (a b : BitVec 64) : (cmpSpec a b).ZF = (a == b) := by
  change (a-b == 0) = (a == b)
  by_cases eq : a = b
  · simp [eq]
  · have ne : a - b ≠ 0 := by intro zero; apply eq; bv_omega
    rw [beq_eq_false_iff_ne.mpr ne,beq_eq_false_iff_ne.mpr eq]

/-- An accepted step of PID 1 at a test: no events, the branch next, the kernel kept, and the
flags of the tested `rax`. -/
theorem test_step {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    (k : Test) (pc : s.RIP = k.pc) {i u es} (step : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ u.RIP = k.next ∧ u.external = s.external ∧
      k.Flags (rax.read s) (StatusFlags.ofRFLAGS u.RFLAGS) := by
  let m := inv.endpoint.refined.machine
  have ready := (m.gateAt active (by rw [pc]; cases k <;> decide)
    (by rw [pc]; cases k <;> decide)).ready (by rw [pc]; cases k <;> decide) i
  obtain ⟨ref, user, _⟩ := m.user active
  have code := m.fetch active (test_code k)
  have atPc : CodeIn (codeRange s.RIP k.bytes) s := pc ▸ code
  obtain ⟨bytes, low⟩ := codeAt_of_codeIn atPc (by cases k <;> decide) (by cases k <;> decide)
  obtain ⟨u', run, _, holds, frame⟩ := engineStep_of_stepExact s pid1 ref i user ready
    (test_effect k i) (test_exact k i) code pc (refusal_of_codeAt s _ (by cases k <;> decide) bytes low)
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans run)
  refine ⟨rfl, holds.rip.trans (by cases k <;> rfl), frame.trans (by cases k <;> rfl), ?_⟩
  cases k with
  | sleep =>
    have zf := holds.flags.2.2.2.1
    change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec (rax.read s) _).ZF at zf
    rw [compare_zero] at zf
    exact zf
  | _ =>
    have sf := holds.flags.2.2.2.2.1
    have zf := holds.flags.2.2.2.1
    change (StatusFlags.ofRFLAGS u.RFLAGS).SF = (rax.read s &&& rax.read s).msb at sf
    change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (rax.read s &&& rax.read s == 0) at zf
    simp only [BitVec.and_self] at sf zf
    exact ⟨sf, zf⟩

/-! ## Branches -/

/-- What a branch step does: no events, the kernel kept, the flags kept, and the target exactly
when the condition holds. -/
def BranchRun (pc : BitVec 64) (cc : BitVec 4) (target fall : BitVec 64) : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = pc →
    ∀ {i u es}, Engine.step P s (.run i) = .next u es →
      es = [] ∧ u.external = s.external ∧
        StatusFlags.ofRFLAGS u.RFLAGS = StatusFlags.ofRFLAGS s.RFLAGS ∧
        u.RIP = if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) then target else fall

/-- The `jcc rel32` branches. -/
inductive Br | forkSign | forkZero | close1 | close2 | close3 deriving DecidableEq

def Br.pc : Br → BitVec 64
  | .forkSign => 0x4037ad | .forkZero => 0x4037b3 | .close1 => 0x4037e1 | .close2 => 0x403805
  | .close3 => 0x403829

def Br.cc : Br → BitVec 4
  | .forkZero => 4
  | _ => 8

def Br.disp : Br → BitVec 32
  | .forkSign => 0x2ae | .forkZero => 0xc8b | .close1 => 0x1fec | .close2 => 0x1fc8
  | .close3 => 0x1fa4

def Br.bytes (k : Br) : List UInt8 := 0x0f :: jccOpcode32 k.cc :: immBytes 32 k.disp

/-- The taken target. -/
def Br.target : Br → BitVec 64
  | .forkSign => 0x403a61 | .forkZero => 0x404444 | .close1 | .close2 | .close3 => 0x4057d3

/-- The fall-through PC. -/
def Br.fall : Br → BitVec 64
  | .forkSign => 0x4037b3 | .forkZero => 0x4037b9 | .close1 => 0x4037e7 | .close2 => 0x40380b
  | .close3 => 0x40382f

private theorem br_code (k : Br) : ∀ x ∈ codeRange k.pc k.bytes, x ∈ Img.code := by
  apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections])
    (k.pc.toNat - 0x400000) 6
  all_goals cases k <;> decide +kernel

/-- Adapted from Contracts/Cleanup/FlagBranch.lean:22-47 (`jump_run`), for an accepted step. -/
theorem br_run (k : Br) : BranchRun k.pc k.cc k.target k.fall := by
  intro h s w inv active pc i u es step
  obtain ⟨task, exec, _⟩ := inv.endpoint.refined.machine.user active
  have ready := (inv.endpoint.refined.machine.gateAt active (by rw [pc]; cases k <;> decide)
    (by rw [pc]; cases k <;> decide)).ready (by rw [pc]; cases k <;> decide) i
  have fetch : CodeIn (codeRange k.pc k.bytes) s := inv.endpoint.refined.machine.fetch active (br_code k)
  have atPc : CodeIn (codeRange s.RIP k.bytes) s := pc ▸ fetch
  obtain ⟨bytes, low⟩ := codeAt_of_codeIn atPc (by cases k <;> decide) (by cases k <;> decide)
  have free := refusal_of_codeAt s k.bytes (by cases k <;> decide) bytes low
  letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  obtain ⟨u', run, _, holds, frame⟩ := engineStep_of_stepExact s pid1 task i exec ready
    (jcc_rel32_effect_step (σ := KernelData) k.pc k.cc k.disp)
    (jcc_rel32_effect_exact (σ := KernelData) k.pc k.cc k.disp) fetch
    ⟨pc, fun _ => by change _ < 2^47; cases k <;> decide⟩ free
  have flags := holds.agrees.agree .flags (by simp [jccEffect]) rfl
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans run)
  refine ⟨rfl, frame, flags, ?_⟩
  have rip := holds.rip
  change u.RIP = (if condHolds k.cc _ then branchTarget k.pc 6 (k.disp.signExtend 64) else k.pc + 6) at rip
  rw [rip]
  have t : branchTarget k.pc 6 (k.disp.signExtend 64) = k.target := by cases k <;> decide +kernel
  have f : k.pc + 6 = k.fall := by cases k <;> decide +kernel
  rw [t, f]

private theorem loop_code : ∀ x ∈ codeRange 0x403852 (jccOpcode8 4 :: immBytes 8 0xeb), x ∈ Img.code := by
  apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections])
    (0x403852 - 0x400000) 2
  all_goals decide +kernel

/-- The EINTR branch `je 0x40383f` at 0x403852 of the sleep loop. Adapted from
Contracts/Cleanup/RetryBranch.lean:162-206 (`steps`, its `jcc rel8` half). -/
theorem loop_run : BranchRun 0x403852 4 0x40383f 0x403854 := by
  intro h s w inv active pc i u es step
  obtain ⟨task, exec, _⟩ := inv.endpoint.refined.machine.user active
  have ready := (inv.endpoint.refined.machine.gateAt active (by rw [pc]; decide)
    (by rw [pc]; decide)).ready (by rw [pc]; decide) i
  have fetch : CodeIn (codeRange 0x403852 (jccOpcode8 4 :: immBytes 8 0xeb)) s :=
    inv.endpoint.refined.machine.fetch active loop_code
  have atPc : CodeIn (codeRange s.RIP (jccOpcode8 4 :: immBytes 8 0xeb)) s := pc ▸ fetch
  obtain ⟨bytes, low⟩ := codeAt_of_codeIn atPc (by decide) (by decide)
  have free := refusal_of_codeAt s _ (by decide) bytes low
  letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  obtain ⟨u', run, _, holds, frame⟩ := engineStep_of_stepExact s pid1 task i exec ready
    (jcc_rel8_effect_step (σ := KernelData) 0x403852 4 0xeb)
    (jcc_rel8_effect_exact (σ := KernelData) 0x403852 4 0xeb) fetch
    ⟨pc, fun _ => by change (0x40383f : BitVec 64).toNat < 2^47; decide⟩ free
  have flags := holds.agrees.agree .flags (by simp [jccEffect]) rfl
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans run)
  refine ⟨rfl, frame, flags, ?_⟩
  have rip := holds.rip
  change u.RIP = (if condHolds 4 _ then branchTarget 0x403852 2 ((0xeb : BitVec 8).signExtend 64)
    else 0x403852 + 2) at rip
  rw [rip]
  rfl

end ProvableZdr.Gate.Proof.Sub.PhaseWindows
