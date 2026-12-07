import ProvableZdr.Gate.Contracts.CallSetup.LocalStores
import LinuxUserProofs.Lift.Engine
import X86Proofs.Instructions.Mov.Generated.MR.Triple
import ProvableZdr.Gate.Contracts.CallSetup.StoreRanges
import ProvableZdr.Gate.Contracts.CallSetup.SlotStores

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge CallSetup X86 X86Proofs X86.UserProcess

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private noncomputable def fdStoreLocation : Control.Location :=
  ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩,121,350,Img.Fn.f_400980.b121 Img.place_f_400980⟩

/-- On the successful create path the machine writes EAX to the model descriptor slot. -/
theorem weights_created_fd_store {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (pc : s.RIP = 0x400ff3) (step : Engine.step P s (.run i) = .next u es) :
    memLoad u.external 0x5510dc 32 = (s.regValue .rax).setWidth 32 := by
  have gate := m.gateAt active (by rw [pc]; decide) (by rw [pc]; decide)
  have ready := gate.ready (by rw [pc]; decide +kernel) i
  let bs : List UInt8 := [0x89,0x05,0xe3,0x00,0x15,0x00]
  have fetched : CodeIn (codeRange 0x400ff3 bs) s := by
    apply m.fetch active
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0xff3 6 <;> decide +kernel
  have free := refusal_of_codeAt s bs (by decide) (by rw [pc]; exact fun j hj => (fetched _ (mem_codeRange _ _ j hj)).2) (by rw [pc]; decide)
  obtain ⟨task,user,_⟩ := m.user active
  have located : Control.locate 0x400ff3 = some fdStoreLocation := by kernel_rfl
  have guards := gate.pre (pc.symm ▸ located) i
  have ip : s.RIP = Img.place_f_400980.pc Img.Fn.f_400980.code 350 := pc
  have pre := (guards.1 ip).1
  obtain ⟨v,run,_,effect,_⟩ := engineStep_of_stepExact s pid1 task i user ready
    (StepEffectAt.of_models (fun _ => mov_m32_r32_low_effect_step_data 0x400ff3 0 (.rip 0x1500e3) (by decide) (by decide) (by decide)) _ _)
    (StepExactAt.of_models (fun _ => mov_m32_r32_low_effect_exact_data 0x400ff3 0 (.rip 0x1500e3) (by decide) (by decide) (by decide)) _ _)
    fetched pre free
  cases (Step.Result.next.inj (run.symm.trans step)).1
  exact effect.writes

private noncomputable def fdLoadLocation : Control.Location :=
  ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩,125,1202,Img.Fn.f_4011a0.b125 Img.place_f_4011a0⟩

/-- The WEIGHTS writer sign-extends the session descriptor into R12. -/
theorem weights_writer_fd_load {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (pc : s.RIP = 0x4031cb) (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .r12 = (memLoad s.external (s.regValue .rbx + 0x10309c) 32).signExtend 64 := by
  have gate := m.gateAt active (by rw [pc]; decide) (by rw [pc]; decide)
  have ready := gate.ready (by rw [pc]; decide +kernel) i
  let bs : List UInt8 := [0x4c,0x63,0xa3,0x9c,0x30,0x10,0x00]
  have fetched : CodeIn (codeRange 0x4031cb bs) s := by
    apply m.fetch active
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x31cb 7 <;> decide +kernel
  have free := refusal_of_codeAt s bs (by decide) (by rw [pc]; exact fun j hj => (fetched _ (mem_codeRange _ _ j hj)).2) (by rw [pc]; decide)
  obtain ⟨task,user,_⟩ := m.user active
  have located : Control.locate 0x4031cb = some fdLoadLocation := by kernel_rfl
  have guards := gate.pre (pc.symm ▸ located) i
  have ip : s.RIP = Img.place_f_4011a0.pc Img.Fn.f_4011a0.code 1202 := pc
  have pre := (guards.2.1 ip).1
  obtain ⟨v,run,_,effect,_⟩ := engineStep_of_stepExact s pid1 task i user ready
    (StepEffectAt.of_models (fun _ => movsxd_r64_m32_effect_step_data 0x4031cb 0x4c (by decide) 4 (.base 3 (.d32 0x10309c)) (by decide) (by decide) (by decide)) _ _)
    (StepExactAt.of_models (fun _ => movsxd_r64_m32_effect_exact_data 0x4031cb 0x4c (by decide) 4 (.base 3 (.d32 0x10309c)) (by decide) (by decide) (by decide)) _ _)
    fetched pre free
  cases (Step.Result.next.inj (run.symm.trans step)).1
  exact effect.writes

end ProvableZdr.Gate.Proof.Receive
