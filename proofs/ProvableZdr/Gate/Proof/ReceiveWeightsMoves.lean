import ProvableZdr.Gate.Proof.ReceiveArgs
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import LinuxUserProofs.Step.Effect

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs X86.UserProcess X86Proofs.Lift

inductive WeightsMove where
  | bufferBase | key | nonce | count | labelSize | label | buffer | savedCount
  deriving DecidableEq

def WeightsMove.pc : WeightsMove → BitVec 64
  | .bufferBase => 0x40136d
  | .key => 0x401374
  | .nonce => 0x40137b
  | .count => 0x401383
  | .labelSize => 0x401386
  | .label => 0x40138b
  | .buffer => 0x401392
  | .savedCount => 0x401395

private def WeightsMove.bytes : WeightsMove → List UInt8
  | .bufferBase => [0x4c,0x8d,0xb3,0x80,0x30,0x00,0x00]
  | .key => [0x48,0x8d,0xbb,0x60,0x30,0x00,0x00]
  | .nonce => [0x48,0x8d,0xb4,0x24,0xe0,0x01,0x00,0x00]
  | .count => [0x49,0x89,0xc9]
  | .labelSize => [0xb9,0x08,0x00,0x00,0x00]
  | .label => [0x48,0xc7,0xc2,0xd0,0x70,0x40,0x00]
  | .buffer => [0x4d,0x89,0xf0]
  | .savedCount => [0x4d,0x89,0xcf]

def WeightsMove.dest : WeightsMove → Syntax.Reg
  | .bufferBase => .r14
  | .key => .rdi
  | .nonce => .rsi
  | .count => .r9
  | .labelSize => .rcx
  | .label => .rdx
  | .buffer => .r8
  | .savedCount => .r15

def WeightsMove.value (r : Syntax.Reg → BitVec 64) : WeightsMove → BitVec 64
  | .bufferBase => r .rbx + 0x3080
  | .key => r .rbx + 0x3060
  | .nonce => r .rsp + 0x1e0
  | .count => r .rcx
  | .labelSize => 8
  | .label => 0x4070d0
  | .buffer => r .r14
  | .savedCount => r .r9

private def WeightsMove.effect (move : WeightsMove) : KernelState → X86Proofs.Effect :=
  match move with
  | .bufferBase => leaR64Effect move.pc 14 (.base 3 (.d32 0x3080))
  | .key => leaR64Effect move.pc 7 (.base 3 (.d32 0x3060))
  | .nonce => leaR64Effect move.pc 6 (.sib 4 none 0 (.d32 0x1e0))
  | .count => movR64R64Effect move.pc 9 1
  | .labelSize => movR32Imm32Effect move.pc 5 1 0x8
  | .label => movR64Imm32Effect move.pc 2 0x4070d0
  | .buffer => movR64R64Effect move.pc 8 14
  | .savedCount => movR64R64Effect move.pc 15 9

private theorem WeightsMove.code (move : WeightsMove) : ∀ x ∈ codeRange move.pc move.bytes, x ∈ Img.code := by
  cases move
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x136d 7 <;> decide +kernel
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x1374 7 <;> decide +kernel
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x137b 8 <;> decide +kernel
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x1383 3 <;> decide +kernel
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x1386 5 <;> decide +kernel
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x138b 7 <;> decide +kernel
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x1392 3 <;> decide +kernel
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x1395 3 <;> decide +kernel

private theorem WeightsMove.run (move : WeightsMove) {s : KernelState}
    (code : CodeIn Img.code s) {ref : KernelData.UserExecution s.external pid1}
    (found : s.external.userExecution? pid1 = some ref) (pc : s.RIP = move.pc)
    (i : StepInputs) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ ReadyToStepAt i.tsc i.pageFaultPresent u ∧
      u.external = s.external ∧ fixedPart u = fixedPart s ∧ u.RIP = move.pc + BitVec.ofNat 64 move.bytes.length ∧
      ∀ r, u.regValue r = if r = move.dest then move.value s.regValue else s.regValue r := by
  have fetched : CodeIn (codeRange move.pc move.bytes) s := fun x mem => code x (move.code x mem)
  have source : CodeIn (codeRange s.RIP move.bytes) s := pc ▸ fetched
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn source (by cases move <;> decide) (by cases move <;> decide)
  have free := refusal_of_codeAt s move.bytes (by cases move <;> decide) bytes low
  have effect : StepEffectAt i.tsc i.pageFaultPresent (fun t => t.RIP = move.pc)
      (codeRange move.pc move.bytes) move.effect := by
    cases move
    · exact StepEffectAt.of_model (lea_r64_effect_step 0x40136d 0x4c (by decide) 6 (.base 3 (.d32 0x3080)) (by decide) (by decide) (by decide)) _ _
    · exact StepEffectAt.of_model (lea_r64_effect_step 0x401374 0x48 (by decide) 7 (.base 3 (.d32 0x3060)) (by decide) (by decide) (by decide)) _ _
    · exact StepEffectAt.of_model (lea_r64_effect_step 0x40137b 0x48 (by decide) 6 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide)) _ _
    · exact StepEffectAt.of_model (mov_r64_r64_effect_step 0x401383 0x49 0xc9 (by decide) (by decide)) _ _
    · exact StepEffectAt.of_model (mov_r32_imm32_effect_step 0x401386 0xb9 (by decide) 0x8) _ _
    · exact StepEffectAt.of_model (mov_r64_imm32_effect_step 0x40138b 0x48 0xc2 (by decide) (by decide) (by decide) 0x4070d0) _ _
    · exact StepEffectAt.of_model (mov_r64_r64_effect_step 0x401392 0x4d 0xf0 (by decide) (by decide)) _ _
    · exact StepEffectAt.of_model (mov_r64_r64_effect_step 0x401395 0x4d 0xcf (by decide) (by decide)) _ _
  have precise : StepExactAt i.tsc i.pageFaultPresent (fun t => t.RIP = move.pc)
      (codeRange move.pc move.bytes) move.effect := by
    cases move
    · exact StepExactAt.of_model (lea_r64_effect_exact 0x40136d 0x4c (by decide) 6 (.base 3 (.d32 0x3080)) (by decide) (by decide) (by decide)) _ _
    · exact StepExactAt.of_model (lea_r64_effect_exact 0x401374 0x48 (by decide) 7 (.base 3 (.d32 0x3060)) (by decide) (by decide) (by decide)) _ _
    · exact StepExactAt.of_model (lea_r64_effect_exact 0x40137b 0x48 (by decide) 6 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide)) _ _
    · exact StepExactAt.of_model (mov_r64_r64_effect_exact 0x401383 0x49 0xc9 (by decide) (by decide)) _ _
    · exact StepExactAt.of_model (mov_r32_imm32_effect_exact 0x401386 0xb9 (by decide) 0x8) _ _
    · exact StepExactAt.of_model (mov_r64_imm32_effect_exact 0x40138b 0x48 0xc2 (by decide) (by decide) (by decide) 0x4070d0) _ _
    · exact StepExactAt.of_model (mov_r64_r64_effect_exact 0x401392 0x4d 0xf0 (by decide) (by decide)) _ _
    · exact StepExactAt.of_model (mov_r64_r64_effect_exact 0x401395 0x4d 0xcf (by decide) (by decide)) _ _
  obtain ⟨u,run,next,holds,kernel⟩ := engineStep_of_stepExact s pid1 ref i found ready effect precise fetched pc free
  refine ⟨u,run,next,?_,holds.agrees.rest,?_,?_⟩
  · cases move <;> exact kernel
  · cases move <;> exact holds.rip
  · intro r
    have other := holds.agrees.agree (.reg (BitVec.ofNat 5 r.fin.val))
    cases move <;> cases r <;> first | exact holds.writes | exact other (by change ¬ _ ∈ [Component.reg _, Component.rip]; decide) rfl


theorem weights_move_run {h s i u es} (move : WeightsMove) (m : Control.MachineControl h s)
    (active : Control.selected s) (pc : s.RIP = move.pc) (run : Engine.step P s (.run i) = .next u es) :
    u.external = s.external ∧ ∀ r, u.regValue r = if r = move.dest then move.value s.regValue else s.regValue r := by
  obtain ⟨ref,found,_⟩ := m.user active
  have ready := (m.gateAt active (by rw [pc]; cases move <;> decide)
    (by rw [pc]; cases move <;> decide)).ready (by rw [pc]; cases move <;> decide +kernel) i
  obtain ⟨v,actual,_,same,_,_,regs⟩ := move.run (m.code active) found pc i ready
  obtain rfl := (Step.Result.next.inj (actual.symm.trans run)).1
  exact ⟨same,regs⟩

end ProvableZdr.Gate.Proof.Receive
