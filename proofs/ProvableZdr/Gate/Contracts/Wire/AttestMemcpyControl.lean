import ProvableZdr.Gate.Contracts.Wire.AttestMemcpyStep

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof Proof.CallSetup LinuxUser LinuxUserProofs X86 X86.UserProcess X86Proofs X86Proofs.Lift

/-- The register-only instructions surrounding the three REP sites. -/
inductive MemcpyPlain where
  | save | low | neg | align | cmp | choose | leadCount | subtract | wordCount | divide | remainder | tailCount
  deriving DecidableEq

structure MemcpyRegs where
  ax : BitVec 64
  cx : BitVec 64
  dx : BitVec 64
  si : BitVec 64
  di : BitVec 64
  r8 : BitVec 64
  deriving DecidableEq

def MemcpyRegs.read (s : KernelState) : MemcpyRegs :=
  ⟨s.regValue .rax,s.regValue .rcx,s.regValue .rdx,s.regValue .rsi,s.regValue .rdi,s.regValue .r8⟩

theorem MemcpyRegs.ext {a b : MemcpyRegs} (ax : a.ax = b.ax) (cx : a.cx = b.cx)
    (dx : a.dx = b.dx) (si : a.si = b.si) (di : a.di = b.di) (r8 : a.r8 = b.r8) : a = b := by
  cases a; cases b; simp_all

def MemcpyPlain.pc : MemcpyPlain → BitVec 64
  | .save => 0x4067f0
  | .low => 0x4067f3
  | .neg => 0x4067f6
  | .align => 0x4067f9
  | .cmp => 0x4067fd
  | .choose => 0x406800
  | .leadCount => 0x406804
  | .subtract => 0x406809
  | .wordCount => 0x40680c
  | .divide => 0x40680f
  | .remainder => 0x406816
  | .tailCount => 0x406819

def MemcpyPlain.bytes : MemcpyPlain → List UInt8
  | .save => [0x48,0x89,0xf8]
  | .low => [0x41,0x89,0xc0]
  | .neg => [0x41,0xf7,0xd8]
  | .align => [0x41,0x83,0xe0,0x07]
  | .cmp => [0x4c,0x39,0xc2]
  | .choose => [0x4c,0x0f,0x42,0xc2]
  | .leadCount => [0x4c,0x89,0xc1]
  | .subtract => [0x4c,0x29,0xc2]
  | .wordCount => [0x48,0x89,0xd1]
  | .divide => [0x48,0xc1,0xe9,0x03]
  | .remainder => [0x83,0xe2,0x07]
  | .tailCount => [0x48,0x89,0xd1]

def MemcpyPlain.update (op : MemcpyPlain) (r : MemcpyRegs) (carry : Bool) : MemcpyRegs :=
  match op with
  | .save => {r with ax := r.di}
  | .low => {r with r8 := (r.ax.setWidth 32).setWidth 64}
  | .neg => {r with r8 := (-(r.r8.setWidth 32)).setWidth 64}
  | .align => {r with r8 := ((r.r8.setWidth 32) &&& 7).setWidth 64}
  | .cmp => r
  | .choose => {r with r8 := if carry then r.dx else r.r8}
  | .leadCount => {r with cx := r.r8}
  | .subtract => {r with dx := r.dx - r.r8}
  | .wordCount => {r with cx := r.dx}
  | .divide => {r with cx := r.cx >>> 3}
  | .remainder => {r with dx := ((r.dx.setWidth 32) &&& 7).setWidth 64}
  | .tailCount => {r with cx := r.dx}

def memcpyCarry (k : KernelState) := (StatusFlags.ofRFLAGS k.RFLAGS).CF

theorem attest_plain_effect {pc bytes eff h s u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (atPC : s.RIP = pc) (i : StepInputs)
    (ran : Engine.step P s (.run i) = .next u es)
    (gatePC : 0x400000 ≤ pc.toNat ∧ pc.toNat < 0x407000 ∧ pc.toNat ∉ ReleasePC.repeatString)
    (text : ∀ x ∈ codeRange pc bytes, x ∈ Img.code) (free : refusalFree bytes = true)
    (short : bytes.length < 2^32)
    (step : StepEffectAt i.tsc i.pageFaultPresent (fun k => k.RIP = pc) (codeRange pc bytes) eff)
    (exactly : StepExactAt i.tsc i.pageFaultPresent (fun k => k.RIP = pc) (codeRange pc bytes) eff) :
    (eff (attemptState s i.bits)).Holds s u ∧
      u.external = (applyWrites s (eff (attemptState s i.bits)).writes).external := by
  obtain ⟨task,exec,_⟩ := m.user active
  have ready := (m.gateAt active (atPC ▸ gatePC.1) (atPC ▸ gatePC.2.1)).ready (atPC ▸ gatePC.2.2) i
  have fetch := m.fetch active text
  obtain ⟨bytesAt,low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP bytes) s by rw [atPC]; exact fetch)
    (refusalFree_ne_nil free) short
  obtain ⟨v,recorded,_,holds,mem⟩ := engineStep_of_stepExact s pid1 task i exec ready step exactly fetch
    atPC (refusal_of_codeAt s bytes free bytesAt low)
  cases (Step.Result.next.inj (recorded.symm.trans ran)).1
  exact ⟨holds,mem⟩

private theorem plain_text (op : MemcpyPlain) : ∀ x ∈ codeRange op.pc op.bytes, x ∈ Img.code := by
  cases op with
  | save =>
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x67f0 3 <;> decide +kernel
  | low =>
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x67f3 3 <;> decide +kernel
  | neg =>
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x67f6 3 <;> decide +kernel
  | align =>
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x67f9 4 <;> decide +kernel
  | cmp =>
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x67fd 3 <;> decide +kernel
  | choose =>
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x6800 4 <;> decide +kernel
  | leadCount =>
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x6804 3 <;> decide +kernel
  | subtract =>
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x6809 3 <;> decide +kernel
  | wordCount =>
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x680c 3 <;> decide +kernel
  | divide =>
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x680f 4 <;> decide +kernel
  | remainder =>
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x6816 3 <;> decide +kernel
  | tailCount =>
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x6819 3 <;> decide +kernel

local macro "copy_regs " eff:ident " using " written:term : tactic =>
  `(tactic| (apply MemcpyRegs.ext <;> first
    | exact $written
    | exact ($eff).agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl
    | exact ($eff).agrees.agree (.reg 1) (of_decide_eq_true rfl) rfl
    | exact ($eff).agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl
    | exact ($eff).agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl
    | exact ($eff).agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl
    | exact ($eff).agrees.agree (.reg 8) (of_decide_eq_true rfl) rfl))

/-- Register and memory effects of each non-string instruction in memcpy on
an actual engine edge. Only the CMP carry is read by the following CMOVB. -/
theorem memcpy_plain_step_with_r12 {h s u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (op : MemcpyPlain) (pc : s.RIP = op.pc) (i : StepInputs)
    (ran : Engine.step P s (.run i) = .next u es) :
    u.regValue .r12 = s.regValue .r12 ∧ u.RIP = op.pc + BitVec.ofNat 64 op.bytes.length ∧ u.external = s.external ∧
    MemcpyRegs.read u = op.update (MemcpyRegs.read s) (memcpyCarry s) ∧
    (op = .cmp → memcpyCarry u = decide ((s.regValue .rdx).toNat < (s.regValue .r8).toNat)) := by
  cases op with
  | save =>
    obtain ⟨eff,mem⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text .save) (by decide) (by decide)
      (StepEffectAt.of_model (mov_r64_r64_effect_step 0x4067f0 0x48 0xf8 (by decide) (by decide)) _ _)
      (StepExactAt.of_model (mov_r64_r64_effect_exact 0x4067f0 0x48 0xf8 (by decide) (by decide)) _ _)
    refine ⟨eff.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl,eff.rip,mem,by copy_regs eff using eff.writes,?_⟩
    intro bad; cases bad
  | low =>
    obtain ⟨eff,mem⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text .low) (by decide) (by decide)
      (StepEffectAt.of_model (mov_r32_r32_rex_effect_step 0x4067f3 0x41 0xc0 (by decide) (by decide)) _ _)
      (StepExactAt.of_model (mov_r32_r32_rex_effect_exact 0x4067f3 0x41 0xc0 (by decide) (by decide)) _ _)
    refine ⟨eff.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl,eff.rip,mem,by copy_regs eff using eff.writes,?_⟩
    intro bad; cases bad
  | neg =>
    obtain ⟨eff,mem⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text .neg) (by decide) (by decide)
      (StepEffectAt.of_model (neg_r32_rex_effect_step 0x4067f6 0x41 0xd8 (by decide) (by decide) (by decide)) _ _)
      (StepExactAt.of_model (neg_r32_rex_effect_exact 0x4067f6 0x41 0xd8 (by decide) (by decide) (by decide)) _ _)
    refine ⟨eff.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl,eff.rip,mem,by copy_regs eff using eff.writes,?_⟩
    intro bad; cases bad
  | align =>
    obtain ⟨eff,mem⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text .align) (by decide) (by decide)
      (StepEffectAt.of_model (and_r32_imm8_rex_effect_step 0x4067f9 0x41 0xe0 0x7 (by decide) (by decide) (by decide)) _ _)
      (StepExactAt.of_model (and_r32_imm8_rex_effect_exact 0x4067f9 0x41 0xe0 0x7 (by decide) (by decide) (by decide)) _ _)
    refine ⟨eff.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl,eff.rip,mem,by copy_regs eff using eff.writes,?_⟩
    intro bad; cases bad
  | cmp =>
    obtain ⟨eff,mem⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text .cmp) (by decide) (by decide)
      (StepEffectAt.of_model (cmp_r64_r64_effect_step 0x4067fd 0x4c 0xc2 (by decide) (by decide)) _ _)
      (StepExactAt.of_model (cmp_r64_r64_effect_exact 0x4067fd 0x4c 0xc2 (by decide) (by decide)) _ _)
    refine ⟨eff.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl,eff.rip,mem,by copy_regs eff using eff.writes,?_⟩
    intro _; exact eff.flags.1
  | choose =>
    obtain ⟨eff,mem⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text .choose) (by decide) (by decide)
      (StepEffectAt.of_model (StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x406800 2 0x4c (by decide) 0xc2 (by decide) c)) _ _)
      (StepExactAt.of_model (StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x406800 2 0x4c (by decide) 0xc2 (by decide) c)) _ _)
    have val := eff.writes
    change u.regValue .r8 = (if condHolds 2 (StatusFlags.ofRFLAGS s.RFLAGS) then s.regValue .rdx else s.regValue .r8) at val
    rw [condHolds_2] at val
    refine ⟨eff.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl,eff.rip,mem,by copy_regs eff using val,?_⟩
    intro bad; cases bad
  | leadCount =>
    obtain ⟨eff,mem⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text .leadCount) (by decide) (by decide)
      (StepEffectAt.of_model (mov_r64_r64_effect_step 0x406804 0x4c 0xc1 (by decide) (by decide)) _ _)
      (StepExactAt.of_model (mov_r64_r64_effect_exact 0x406804 0x4c 0xc1 (by decide) (by decide)) _ _)
    refine ⟨eff.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl,eff.rip,mem,by copy_regs eff using eff.writes,?_⟩
    intro bad; cases bad
  | subtract =>
    obtain ⟨eff,mem⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text .subtract) (by decide) (by decide)
      (StepEffectAt.of_model (sub_r64_r64_effect_step 0x406809 0x4c 0xc2 (by decide) (by decide)) _ _)
      (StepExactAt.of_model (sub_r64_r64_effect_exact 0x406809 0x4c 0xc2 (by decide) (by decide)) _ _)
    refine ⟨eff.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl,eff.rip,mem,by copy_regs eff using eff.writes,?_⟩
    intro bad; cases bad
  | wordCount =>
    obtain ⟨eff,mem⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text .wordCount) (by decide) (by decide)
      (StepEffectAt.of_model (mov_r64_r64_effect_step 0x40680c 0x48 0xd1 (by decide) (by decide)) _ _)
      (StepExactAt.of_model (mov_r64_r64_effect_exact 0x40680c 0x48 0xd1 (by decide) (by decide)) _ _)
    refine ⟨eff.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl,eff.rip,mem,by copy_regs eff using eff.writes,?_⟩
    intro bad; cases bad
  | divide =>
    obtain ⟨eff,mem⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text .divide) (by decide) (by decide)
      (StepEffectAt.of_model (shr_r64_imm8_effect_step 0x40680f 0x48 0xe9 0x3 (by decide) (by decide) (by decide)) _ _)
      (StepExactAt.of_model (shr_r64_imm8_effect_exact 0x40680f 0x48 0xe9 0x3 (by decide) (by decide) (by decide)) _ _)
    refine ⟨eff.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl,eff.rip,mem,by copy_regs eff using eff.writes,?_⟩
    intro bad; cases bad
  | remainder =>
    obtain ⟨eff,mem⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text .remainder) (by decide) (by decide)
      (StepEffectAt.of_model (and_r32_imm8_effect_step 0x406816 0xe2 0x7 (by decide) (by decide)) _ _)
      (StepExactAt.of_model (and_r32_imm8_effect_exact 0x406816 0xe2 0x7 (by decide) (by decide)) _ _)
    refine ⟨eff.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl,eff.rip,mem,by copy_regs eff using eff.writes,?_⟩
    intro bad; cases bad
  | tailCount =>
    obtain ⟨eff,mem⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text .tailCount) (by decide) (by decide)
      (StepEffectAt.of_model (mov_r64_r64_effect_step 0x406819 0x48 0xd1 (by decide) (by decide)) _ _)
      (StepExactAt.of_model (mov_r64_r64_effect_exact 0x406819 0x48 0xd1 (by decide) (by decide)) _ _)
    refine ⟨eff.agrees.agree (.reg 12) (of_decide_eq_true rfl) rfl,eff.rip,mem,by copy_regs eff using eff.writes,?_⟩
    intro bad; cases bad

theorem memcpy_plain_step {h s u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (op : MemcpyPlain) (pc : s.RIP = op.pc) (i : StepInputs)
    (ran : Engine.step P s (.run i) = .next u es) :
    u.RIP = op.pc + BitVec.ofNat 64 op.bytes.length ∧ u.external = s.external ∧
    MemcpyRegs.read u = op.update (MemcpyRegs.read s) (memcpyCarry s) ∧
    (op = .cmp → memcpyCarry u = decide ((s.regValue .rdx).toNat < (s.regValue .r8).toNat)) :=
  (memcpy_plain_step_with_r12 m active op pc i ran).2

/-- No non-string memcpy instruction writes RBX or RSP. -/
theorem memcpy_plain_step_frame {h s u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (op : MemcpyPlain) (pc : s.RIP = op.pc) (i : StepInputs)
    (ran : Engine.step P s (.run i) = .next u es) :
    u.regValue .rbx = s.regValue .rbx ∧ u.regValue .rsp = s.regValue .rsp := by
  cases op with
  | save =>
    obtain ⟨eff,_⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text .save) (by decide) (by decide)
      (StepEffectAt.of_model (mov_r64_r64_effect_step 0x4067f0 0x48 0xf8 (by decide) (by decide)) _ _)
      (StepExactAt.of_model (mov_r64_r64_effect_exact 0x4067f0 0x48 0xf8 (by decide) (by decide)) _ _)
    exact ⟨eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl,eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl⟩
  | low =>
    obtain ⟨eff,_⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text .low) (by decide) (by decide)
      (StepEffectAt.of_model (mov_r32_r32_rex_effect_step 0x4067f3 0x41 0xc0 (by decide) (by decide)) _ _)
      (StepExactAt.of_model (mov_r32_r32_rex_effect_exact 0x4067f3 0x41 0xc0 (by decide) (by decide)) _ _)
    exact ⟨eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl,eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl⟩
  | neg =>
    obtain ⟨eff,_⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text .neg) (by decide) (by decide)
      (StepEffectAt.of_model (neg_r32_rex_effect_step 0x4067f6 0x41 0xd8 (by decide) (by decide) (by decide)) _ _)
      (StepExactAt.of_model (neg_r32_rex_effect_exact 0x4067f6 0x41 0xd8 (by decide) (by decide) (by decide)) _ _)
    exact ⟨eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl,eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl⟩
  | align =>
    obtain ⟨eff,_⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text .align) (by decide) (by decide)
      (StepEffectAt.of_model (and_r32_imm8_rex_effect_step 0x4067f9 0x41 0xe0 0x7 (by decide) (by decide) (by decide)) _ _)
      (StepExactAt.of_model (and_r32_imm8_rex_effect_exact 0x4067f9 0x41 0xe0 0x7 (by decide) (by decide) (by decide)) _ _)
    exact ⟨eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl,eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl⟩
  | cmp =>
    obtain ⟨eff,_⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text .cmp) (by decide) (by decide)
      (StepEffectAt.of_model (cmp_r64_r64_effect_step 0x4067fd 0x4c 0xc2 (by decide) (by decide)) _ _)
      (StepExactAt.of_model (cmp_r64_r64_effect_exact 0x4067fd 0x4c 0xc2 (by decide) (by decide)) _ _)
    exact ⟨eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl,eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl⟩
  | choose =>
    obtain ⟨eff,_⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text .choose) (by decide) (by decide)
      (StepEffectAt.of_model (StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x406800 2 0x4c (by decide) 0xc2 (by decide) c)) _ _)
      (StepExactAt.of_model (StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x406800 2 0x4c (by decide) 0xc2 (by decide) c)) _ _)
    exact ⟨eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl,eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl⟩
  | leadCount =>
    obtain ⟨eff,_⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text .leadCount) (by decide) (by decide)
      (StepEffectAt.of_model (mov_r64_r64_effect_step 0x406804 0x4c 0xc1 (by decide) (by decide)) _ _)
      (StepExactAt.of_model (mov_r64_r64_effect_exact 0x406804 0x4c 0xc1 (by decide) (by decide)) _ _)
    exact ⟨eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl,eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl⟩
  | subtract =>
    obtain ⟨eff,_⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text .subtract) (by decide) (by decide)
      (StepEffectAt.of_model (sub_r64_r64_effect_step 0x406809 0x4c 0xc2 (by decide) (by decide)) _ _)
      (StepExactAt.of_model (sub_r64_r64_effect_exact 0x406809 0x4c 0xc2 (by decide) (by decide)) _ _)
    exact ⟨eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl,eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl⟩
  | wordCount =>
    obtain ⟨eff,_⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text .wordCount) (by decide) (by decide)
      (StepEffectAt.of_model (mov_r64_r64_effect_step 0x40680c 0x48 0xd1 (by decide) (by decide)) _ _)
      (StepExactAt.of_model (mov_r64_r64_effect_exact 0x40680c 0x48 0xd1 (by decide) (by decide)) _ _)
    exact ⟨eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl,eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl⟩
  | divide =>
    obtain ⟨eff,_⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text .divide) (by decide) (by decide)
      (StepEffectAt.of_model (shr_r64_imm8_effect_step 0x40680f 0x48 0xe9 0x3 (by decide) (by decide) (by decide)) _ _)
      (StepExactAt.of_model (shr_r64_imm8_effect_exact 0x40680f 0x48 0xe9 0x3 (by decide) (by decide) (by decide)) _ _)
    exact ⟨eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl,eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl⟩
  | remainder =>
    obtain ⟨eff,_⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text .remainder) (by decide) (by decide)
      (StepEffectAt.of_model (and_r32_imm8_effect_step 0x406816 0xe2 0x7 (by decide) (by decide)) _ _)
      (StepExactAt.of_model (and_r32_imm8_effect_exact 0x406816 0xe2 0x7 (by decide) (by decide)) _ _)
    exact ⟨eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl,eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl⟩
  | tailCount =>
    obtain ⟨eff,_⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text .tailCount) (by decide) (by decide)
      (StepEffectAt.of_model (mov_r64_r64_effect_step 0x406819 0x48 0xd1 (by decide) (by decide)) _ _)
      (StepExactAt.of_model (mov_r64_r64_effect_exact 0x406819 0x48 0xd1 (by decide) (by decide)) _ _)
    exact ⟨eff.agrees.agree (.reg 3) (of_decide_eq_true rfl) rfl,eff.agrees.agree (.reg 4) (of_decide_eq_true rfl) rfl⟩

end ProvableZdr.Gate.Contracts.Wire
