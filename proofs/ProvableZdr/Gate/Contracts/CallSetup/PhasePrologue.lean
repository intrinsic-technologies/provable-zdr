import ProvableZdr.Gate.Contracts.CallSetup.EffectRows
import ProvableZdr.Gate.Contracts.CallSetup.LivePush

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess

local macro "record_site " pc:num "," bytes:term "," idx:num "," depth:num "," step:term "," model:term : term =>
  `(GateEffectSite.ofModels $pc $bytes
      ⟨⟨Img.Fn.f_400014.fn,Img.place_f_400014⟩,0,$idx,Img.Fn.f_400014.b0 Img.place_f_400014⟩
      $step $model (by kernel_rfl)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) ($pc - 0x400000) (List.length $bytes) <;> decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel)
      (by intro s g; exact lifted_pre g,$depth) (by intro s; rfl))

private noncomputable def saveR12 : GateEffectSite :=
  record_site 0x400014, [0x41,0x54], 0, 1,
    (fun t p => StepEffectAt.of_models (fun _ => push_r64_rex_effect_step_data 0x400014 0x41 0x54 (by decide) (by decide)) t p),
    (fun t p => StepExactAt.of_models (fun _ => push_r64_rex_effect_exact_data 0x400014 0x41 0x54 (by decide) (by decide)) t p)

private noncomputable def copyRsp : GateEffectSite :=
  record_site 0x400016, [0x49,0x89,0xe4], 1, 3,
    (fun t p => StepEffectAt.of_model (mov_r64_r64_effect_step 0x400016 0x49 0xe4 (by decide) (by decide)) t p),
    (fun t p => StepExactAt.of_model (mov_r64_r64_effect_exact 0x400016 0x49 0xe4 (by decide) (by decide)) t p)

private noncomputable def gateTop : GateEffectSite :=
  record_site 0x400019, [0x48,0x8d,0x25,0xe0,0x7f,0x04,0], 2, 5,
    (fun t p => StepEffectAt.of_model (lea_r64_effect_step 0x400019 0x48 (by decide) 4 (.rip 0x47fe0) (by decide) (by decide) (by decide)) t p),
    (fun t p => StepExactAt.of_model (lea_r64_effect_exact 0x400019 0x48 (by decide) 4 (.rip 0x47fe0) (by decide) (by decide) (by decide)) t p)

/-- PUSH R12, MOV R12,RSP and the gate stack pivot preserve the session
argument, including on the first instruction's real backing-store write. -/
theorem record_prologue_rdi {h s i u es} (machine : Control.MachineControl h s)
    (active : Control.selected s) (pc : s.RIP ∈ [0x400014,0x400016,0x400019])
    (actual : Engine.step P s (.run i) = .next u es) : CryptoBridge.KernelTables s u ∧ u.regValue .rdi = s.regValue .rdi := by
  have one (row : GateEffectSite) (ip : s.RIP = row.pc)
      (away : Component.reg 7 ∉ (row.effect (attemptState s i.bits)).components) :
      CryptoBridge.KernelTables s u ∧ u.regValue .rdi = s.regValue .rdi := by
    have held := (row.step machine active ip actual).1
    exact ⟨CryptoBridge.kernelTables_of_effect held,held.agrees.agree (.reg 7) away rfl⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at pc
  rcases pc with ip | ip | ip
  · exact one saveR12 ip (by change Component.reg 7 ∉ (pushR64Effect 0x400014 2 12 (attemptState s i.bits)).components; rw [pushR64Effect_components]; simp <;> decide)
  · exact one copyRsp ip (by change Component.reg 7 ∉ [.reg 12,.rip]; decide)
  · exact one gateTop ip (by change Component.reg 7 ∉ [.reg 4,.rip]; decide)

end ProvableZdr.Gate.Proof.CallSetup
