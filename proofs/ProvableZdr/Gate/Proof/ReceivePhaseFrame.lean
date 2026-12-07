import ProvableZdr.Gate.Proof.ReceiveStores
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Setcc
import X86Proofs.Lift.Generated.Footprints.Bswap
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.Jmp

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess X86Proofs.Lift

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem register_step_frame {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    {ip : BitVec 64} (pc : s.RIP = ip) (actual : Engine.step P s (.run i) = .next u es)
    {pre : KernelState → Prop} {eff : KernelState → X86Proofs.Effect} (bytes : List UInt8)
    (step : StepEffectAt i.tsc i.pageFaultPresent pre (codeRange ip bytes) eff)
    (precise : StepExactAt i.tsc i.pageFaultPresent pre (codeRange ip bytes) eff)
    (guard : pre (attemptState s i.bits))
    (loaded : ∀ x ∈ codeRange ip bytes, x ∈ Img.code)
    (free : refusalFree bytes = true) (low : ip.toNat + bytes.length ≤ LinuxUserProofs.Memory.userLimit)
    (inText : 0x400000 ≤ ip.toNat ∧ ip.toNat < 0x407000)
    (single : ip.toNat ∉ ReleasePC.repeatString)
    (same : (applyWrites s (eff (attemptState s i.bits)).writes).external = s.external) :
    u.external = s.external := by
  have gate := m.gateAt active (pc ▸ inText.1) (pc ▸ inText.2)
  have code := m.fetch active loaded
  have executable := refusal_of_codeAt s bytes free (by
    rw [pc]; exact fun j hj => (code _ (mem_codeRange _ _ j hj)).2) (pc ▸ low)
  obtain ⟨task,user,_⟩ := m.user active
  obtain ⟨v,run,_,_,changed⟩ := engineStep_of_stepExact s pid1 task i user
    (gate.ready (pc ▸ single) i) step precise code guard executable
  rw [← (Step.Result.next.inj (run.symm.trans actual)).1]
  exact changed.trans same

private theorem keep_4011c7 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x4011c7) (actual : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  apply register_step_frame m active pc actual [0x83,0xfa,0x06]
    (StepEffectAt.of_model (cmp_r32_imm8_effect_step 0x4011c7 0xfa 0x6 (by decide) (by decide)) _ _)
    (StepExactAt.of_model (cmp_r32_imm8_effect_exact 0x4011c7 0xfa 0x6 (by decide) (by decide)) _ _)
  · exact pc
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x11c7 3 <;> decide +kernel
  all_goals first | rfl | decide +kernel

private theorem keep_4011ca {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x4011ca) (actual : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  apply register_step_frame m active pc actual [0x48,0xc7,0xc6,0xe0,0x70,0x40,0x00]
    (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x4011ca 0x48 0xc6 (by decide) (by decide) (by decide) 0x4070e0) _ _)
    (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x4011ca 0x48 0xc6 (by decide) (by decide) (by decide) 0x4070e0) _ _)
  · exact pc
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x11ca 7 <;> decide +kernel
  all_goals first | rfl | decide +kernel

private theorem keep_4011d1 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x4011d1) (actual : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  apply register_step_frame m active pc actual [0x48,0xc7,0xc0,0xc6,0x72,0x40,0x00]
    (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x4011d1 0x48 0xc0 (by decide) (by decide) (by decide) 0x4072c6) _ _)
    (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x4011d1 0x48 0xc0 (by decide) (by decide) (by decide) 0x4072c6) _ _)
  · exact pc
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x11d1 7 <;> decide +kernel
  all_goals first | rfl | decide +kernel

private theorem keep_4011d8 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x4011d8) (actual : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  apply register_step_frame m active pc actual [0x48,0x0f,0x44,0xc6]
    (StepEffectAt.of_model (StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x4011d8 4 0x48 (by decide) 0xc6 (by decide) c)) _ _)
    (StepExactAt.of_model (StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x4011d8 4 0x48 (by decide) 0xc6 (by decide) c)) _ _)
  · exact pc
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x11d8 4 <;> decide +kernel
  all_goals first | rfl | decide +kernel

private theorem keep_4011dc {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x4011dc) (actual : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  apply register_step_frame m active pc actual [0x48,0x8b,0xb3,0x90,0x30,0x10,0x00]
    (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data 0x4011dc 0x48 (by decide) 6 (.base 3 (.d32 0x103090)) (by decide) (by decide) (by decide))) _ _)
    (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data 0x4011dc 0x48 (by decide) 6 (.base 3 (.d32 0x103090)) (by decide) (by decide) (by decide))) _ _)
  · let loc : Control.Location := ⟨⟨Img.Fn.f_4011a0.fn,Img.place_f_4011a0⟩,2,16,Img.Fn.f_4011a0.b2 Img.place_f_4011a0⟩
    have found : Control.locate 0x4011dc = some loc := by kernel_rfl
    have ip : s.RIP = Img.place_f_4011a0.pc Img.Fn.f_4011a0.code 16 := pc
    exact (((m.gateAt active (by rw [pc]; decide) (by rw [pc]; decide)).pre (pc.symm ▸ found) i).2.2.2.2.2.2.2.2.2.1 ip).1
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x11dc 7 <;> decide +kernel
  all_goals first | rfl | decide +kernel

private theorem keep_4011e3 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x4011e3) (actual : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  apply register_step_frame m active pc actual [0x48,0x0f,0xce]
    (StepEffectAt.of_model (bswap_r64_effect_step 0x4011e3 0x48 (by decide) 0xce (by decide)) _ _)
    (StepExactAt.of_model (bswap_r64_effect_exact 0x4011e3 0x48 (by decide) 0xce (by decide)) _ _)
  · exact pc
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x11e3 3 <;> decide +kernel
  all_goals first | rfl | decide +kernel

private theorem keep_4011e6 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x4011e6) (actual : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  apply register_step_frame m active pc actual [0x48,0x39,0xb3,0x80,0x30,0x00,0x00]
    (StepEffectAt.of_models (fun _ => (cmp_m64_r64_effect_step_data 0x4011e6 0x48 (by decide) 6 (.base 3 (.d32 0x3080)) (by decide) (by decide) (by decide))) _ _)
    (StepExactAt.of_models (fun _ => (cmp_m64_r64_effect_exact_data 0x4011e6 0x48 (by decide) 6 (.base 3 (.d32 0x3080)) (by decide) (by decide) (by decide))) _ _)
  · let loc : Control.Location := ⟨⟨Img.Fn.f_4011a0.fn,Img.place_f_4011a0⟩,2,18,Img.Fn.f_4011a0.b2 Img.place_f_4011a0⟩
    have found : Control.locate 0x4011e6 = some loc := by kernel_rfl
    have ip : s.RIP = Img.place_f_4011a0.pc Img.Fn.f_4011a0.code 18 := pc
    exact (((m.gateAt active (by rw [pc]; decide) (by rw [pc]; decide)).pre (pc.symm ▸ found) i).2.2.2.2.2.2.2.2.2.2.2.2.2.1 ip).1
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x11e6 7 <;> decide +kernel
  all_goals first | rfl | decide +kernel

private theorem keep_4011ed {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x4011ed) (actual : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  apply register_step_frame m active pc actual [0x0f,0x85,0xea,0x45,0x00,0x00]
    (StepEffectAt.of_models (fun _ => (jcc_rel32_effect_step 0x4011ed 5 0x45ea)) _ _)
    (StepExactAt.of_models (fun _ => (jcc_rel32_effect_exact 0x4011ed 5 0x45ea)) _ _)
  · exact fun _ _ => ⟨pc, fun _ => by rw [memoryLimit_memoryModel]; decide⟩
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x11ed 6 <;> decide +kernel
  all_goals first | rfl | decide +kernel

private theorem keep_4011f3 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x4011f3) (actual : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  apply register_step_frame m active pc actual [0x31,0xff]
    (StepEffectAt.of_model (xor_r32_r32_effect_step 0x4011f3 0xff (by decide)) _ _)
    (StepExactAt.of_model (xor_r32_r32_effect_exact 0x4011f3 0xff (by decide)) _ _)
  · exact pc
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x11f3 2 <;> decide +kernel
  all_goals first | rfl | decide +kernel

private theorem keep_4011f5 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x4011f5) (actual : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  apply register_step_frame m active pc actual [0x83,0xfa,0x06]
    (StepEffectAt.of_model (cmp_r32_imm8_effect_step 0x4011f5 0xfa 0x6 (by decide) (by decide)) _ _)
    (StepExactAt.of_model (cmp_r32_imm8_effect_exact 0x4011f5 0xfa 0x6 (by decide) (by decide)) _ _)
  · exact pc
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x11f5 3 <;> decide +kernel
  all_goals first | rfl | decide +kernel

private theorem keep_4011f8 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x4011f8) (actual : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  apply register_step_frame m active pc actual [0x40,0x0f,0x94,0xc7]
    (StepEffectAt.of_model (StepEffect.atFlags fun c => (setcc_r8_rex_effect_step 0x4011f8 4 0x40 (by decide) 0xc7 (by decide) c)) _ _)
    (StepExactAt.of_model (StepExact.atFlags fun c => (setcc_r8_rex_effect_exact 0x4011f8 4 0x40 (by decide) 0xc7 (by decide) c)) _ _)
  · exact pc
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x11f8 4 <;> decide +kernel
  all_goals first | rfl | decide +kernel

private theorem keep_4011fc {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x4011fc) (actual : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  apply register_step_frame m active pc actual [0xc1,0xe7,0x18]
    (StepEffectAt.of_model (shl_r32_imm8_effect_step 0x4011fc 0xe7 0x18 (by decide) (by decide)) _ _)
    (StepExactAt.of_model (shl_r32_imm8_effect_exact 0x4011fc 0xe7 0x18 (by decide) (by decide)) _ _)
  · exact pc
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x11fc 3 <;> decide +kernel
  all_goals first | rfl | decide +kernel

private theorem keep_40120e {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x40120e) (actual : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  apply register_step_frame m active pc actual [0x4c,0x8d,0x79,0xf8]
    (StepEffectAt.of_model (lea_r64_effect_step 0x40120e 0x4c (by decide) 7 (.base 1 (.d8 0xf8)) (by decide) (by decide) (by decide)) _ _)
    (StepExactAt.of_model (lea_r64_effect_exact 0x40120e 0x4c (by decide) 7 (.base 1 (.d8 0xf8)) (by decide) (by decide) (by decide)) _ _)
  · exact pc
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x120e 4 <;> decide +kernel
  all_goals first | rfl | decide +kernel

private theorem keep_401212 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x401212) (actual : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  apply register_step_frame m active pc actual [0x49,0x81,0xff,0x09,0x00,0x10,0x00]
    (StepEffectAt.of_model (cmp_r64_imm32_effect_step 0x401212 0x49 0xff 0x100009 (by decide) (by decide) (by decide)) _ _)
    (StepExactAt.of_model (cmp_r64_imm32_effect_exact 0x401212 0x49 0xff 0x100009 (by decide) (by decide) (by decide)) _ _)
  · exact pc
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x1212 7 <;> decide +kernel
  all_goals first | rfl | decide +kernel

private theorem keep_401219 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x401219) (actual : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  apply register_step_frame m active pc actual [0x0f,0x83,0xf4,0x44,0x00,0x00]
    (StepEffectAt.of_models (fun _ => (jcc_rel32_effect_step 0x401219 3 0x44f4)) _ _)
    (StepExactAt.of_models (fun _ => (jcc_rel32_effect_exact 0x401219 3 0x44f4)) _ _)
  · exact fun _ _ => ⟨pc, fun _ => by rw [memoryLimit_memoryModel]; decide⟩
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x1219 6 <;> decide +kernel
  all_goals first | rfl | decide +kernel

private theorem keep_40121f {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x40121f) (actual : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  apply register_step_frame m active pc actual [0x49,0x83,0xff,0x10]
    (StepEffectAt.of_model (cmp_r64_imm8_effect_step 0x40121f 0x49 0xff 0x10 (by decide) (by decide) (by decide)) _ _)
    (StepExactAt.of_model (cmp_r64_imm8_effect_exact 0x40121f 0x49 0xff 0x10 (by decide) (by decide) (by decide)) _ _)
  · exact pc
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x121f 4 <;> decide +kernel
  all_goals first | rfl | decide +kernel

private theorem keep_401223 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x401223) (actual : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  apply register_step_frame m active pc actual [0x0f,0x82,0xb4,0x45,0x00,0x00]
    (StepEffectAt.of_models (fun _ => (jcc_rel32_effect_step 0x401223 2 0x45b4)) _ _)
    (StepExactAt.of_models (fun _ => (jcc_rel32_effect_exact 0x401223 2 0x45b4)) _ _)
  · exact fun _ _ => ⟨pc, fun _ => by rw [memoryLimit_memoryModel]; decide⟩
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x1223 6 <;> decide +kernel
  all_goals first | rfl | decide +kernel

private theorem keep_401229 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x401229) (actual : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  apply register_step_frame m active pc actual [0x49,0x89,0xd5]
    (StepEffectAt.of_model (mov_r64_r64_effect_step 0x401229 0x49 0xd5 (by decide) (by decide)) _ _)
    (StepExactAt.of_model (mov_r64_r64_effect_exact 0x401229 0x49 0xd5 (by decide) (by decide)) _ _)
  · exact pc
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x1229 3 <;> decide +kernel
  all_goals first | rfl | decide +kernel

private theorem keep_40122c {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x40122c) (actual : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  apply register_step_frame m active pc actual [0x49,0x89,0xcc]
    (StepEffectAt.of_model (mov_r64_r64_effect_step 0x40122c 0x49 0xcc (by decide) (by decide)) _ _)
    (StepExactAt.of_model (mov_r64_r64_effect_exact 0x40122c 0x49 0xcc (by decide) (by decide)) _ _)
  · exact pc
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x122c 3 <;> decide +kernel
  all_goals first | rfl | decide +kernel

private theorem keep_40122f {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x40122f) (actual : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  apply register_step_frame m active pc actual [0x4c,0x8d,0xb3,0x88,0x30,0x00,0x00]
    (StepEffectAt.of_model (lea_r64_effect_step 0x40122f 0x4c (by decide) 6 (.base 3 (.d32 0x3088)) (by decide) (by decide) (by decide)) _ _)
    (StepExactAt.of_model (lea_r64_effect_exact 0x40122f 0x4c (by decide) 6 (.base 3 (.d32 0x3088)) (by decide) (by decide) (by decide)) _ _)
  · exact pc
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x122f 7 <;> decide +kernel
  all_goals first | rfl | decide +kernel

private theorem keep_401236 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x401236) (actual : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  apply register_step_frame m active pc actual [0x48,0x81,0xc3,0x20,0x30,0x00,0x00]
    (StepEffectAt.of_model (add_r64_imm32_effect_step 0x401236 0x48 0xc3 0x3020 (by decide) (by decide) (by decide)) _ _)
    (StepExactAt.of_model (add_r64_imm32_effect_exact 0x401236 0x48 0xc3 0x3020 (by decide) (by decide) (by decide)) _ _)
  · exact pc
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x1236 7 <;> decide +kernel
  all_goals first | rfl | decide +kernel

private theorem keep_40123d {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x40123d) (actual : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  apply register_step_frame m active pc actual [0x48,0x8d,0xb4,0x24,0xe0,0x01,0x00,0x00]
    (StepEffectAt.of_model (lea_r64_effect_step 0x40123d 0x48 (by decide) 6 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide)) _ _)
    (StepExactAt.of_model (lea_r64_effect_exact 0x40123d 0x48 (by decide) 6 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide)) _ _)
  · exact pc
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x123d 8 <;> decide +kernel
  all_goals first | rfl | decide +kernel

private theorem keep_401245 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x401245) (actual : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  apply register_step_frame m active pc actual [0xb9,0x0f,0x00,0x00,0x00]
    (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x401245 0xb9 (by decide) 0xf) _ _)
    (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x401245 0xb9 (by decide) 0xf) _ _)
  · exact pc
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x1245 5 <;> decide +kernel
  all_goals first | rfl | decide +kernel

private theorem keep_40124a {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x40124a) (actual : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  apply register_step_frame m active pc actual [0x48,0x89,0xdf]
    (StepEffectAt.of_model (mov_r64_r64_effect_step 0x40124a 0x48 0xdf (by decide) (by decide)) _ _)
    (StepExactAt.of_model (mov_r64_r64_effect_exact 0x40124a 0x48 0xdf (by decide) (by decide)) _ _)
  · exact pc
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x124a 3 <;> decide +kernel
  all_goals first | rfl | decide +kernel

private theorem keep_40124d {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x40124d) (actual : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  apply register_step_frame m active pc actual [0x48,0x89,0xc2]
    (StepEffectAt.of_model (mov_r64_r64_effect_step 0x40124d 0x48 0xc2 (by decide) (by decide)) _ _)
    (StepExactAt.of_model (mov_r64_r64_effect_exact 0x40124d 0x48 0xc2 (by decide) (by decide)) _ _)
  · exact pc
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x124d 3 <;> decide +kernel
  all_goals first | rfl | decide +kernel

private theorem keep_401250 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x401250) (actual : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  apply register_step_frame m active pc actual [0x4d,0x89,0xf0]
    (StepEffectAt.of_model (mov_r64_r64_effect_step 0x401250 0x4d 0xf0 (by decide) (by decide)) _ _)
    (StepExactAt.of_model (mov_r64_r64_effect_exact 0x401250 0x4d 0xf0 (by decide) (by decide)) _ _)
  · exact pc
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x1250 3 <;> decide +kernel
  all_goals first | rfl | decide +kernel

private theorem keep_401253 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (pc : s.RIP = 0x401253) (actual : Engine.step P s (.run i) = .next u es) : u.external = s.external := by
  apply register_step_frame m active pc actual [0x4d,0x89,0xf9]
    (StepEffectAt.of_model (mov_r64_r64_effect_step 0x401253 0x4d 0xf9 (by decide) (by decide)) _ _)
    (StepExactAt.of_model (mov_r64_r64_effect_exact 0x401253 0x4d 0xf9 (by decide) (by decide)) _ _)
  · exact pc
  · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x1253 3 <;> decide +kernel
  all_goals first | rfl | decide +kernel

def recordPhasePCs : List (BitVec 64) :=
  [0x4011c7,0x4011ca,0x4011d1,0x4011d8,0x4011dc,0x4011e3,
        0x4011e6,0x4011ed,0x4011f3,0x4011f5,0x4011f8,0x4011fc,
        0x4011ff,0x401206,0x40120e,0x401212,0x401219,0x40121f,
        0x401223,0x401229,0x40122c,0x40122f,0x401236,0x40123d,
        0x401245,0x40124a,0x40124d,0x401250,0x401253]

/-- The 29 dispatcher instructions preserve the selected task's kernel
tables. Only the two nonce stores write memory, both below the body. -/
theorem record_phase_run_frame {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (actual : Engine.step P s (.run i) = .next u es)
    (source : s.RIP ∈ recordPhasePCs) :
    CryptoBridge.KernelTables s u ∧ ∀ offset : Nat,
      Control.gateByte u (0x4510c0+offset) = Control.gateByte s (0x4510c0+offset) := by
  have unchanged (same : u.external = s.external) :
      CryptoBridge.KernelTables s u ∧ ∀ offset : Nat,
        Control.gateByte u (0x4510c0+offset) = Control.gateByte s (0x4510c0+offset) := by
    exact ⟨by unfold CryptoBridge.KernelTables; rw [same], fun _ => by simp only [Control.gateByte,same]⟩
  have nonce (pc : s.RIP = 0x4011ff ∨ s.RIP = 0x401206) :
      CryptoBridge.KernelTables s u ∧ ∀ offset : Nat,
        Control.gateByte u (0x4510c0+offset) = Control.gateByte s (0x4510c0+offset) := by
    refine ⟨?_, record_nonce_run_preserves m active pc actual⟩
    unfold CryptoBridge.KernelTables
    rw [record_nonce_run_store m active pc actual]
  simp only [recordPhasePCs,List.mem_cons,List.not_mem_nil,or_false] at source
  rcases source with pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc
  · exact unchanged (keep_4011c7 m active pc actual)
  · exact unchanged (keep_4011ca m active pc actual)
  · exact unchanged (keep_4011d1 m active pc actual)
  · exact unchanged (keep_4011d8 m active pc actual)
  · exact unchanged (keep_4011dc m active pc actual)
  · exact unchanged (keep_4011e3 m active pc actual)
  · exact unchanged (keep_4011e6 m active pc actual)
  · exact unchanged (keep_4011ed m active pc actual)
  · exact unchanged (keep_4011f3 m active pc actual)
  · exact unchanged (keep_4011f5 m active pc actual)
  · exact unchanged (keep_4011f8 m active pc actual)
  · exact unchanged (keep_4011fc m active pc actual)
  · exact nonce (Or.inl pc)
  · exact nonce (Or.inr pc)
  · exact unchanged (keep_40120e m active pc actual)
  · exact unchanged (keep_401212 m active pc actual)
  · exact unchanged (keep_401219 m active pc actual)
  · exact unchanged (keep_40121f m active pc actual)
  · exact unchanged (keep_401223 m active pc actual)
  · exact unchanged (keep_401229 m active pc actual)
  · exact unchanged (keep_40122c m active pc actual)
  · exact unchanged (keep_40122f m active pc actual)
  · exact unchanged (keep_401236 m active pc actual)
  · exact unchanged (keep_40123d m active pc actual)
  · exact unchanged (keep_401245 m active pc actual)
  · exact unchanged (keep_40124a m active pc actual)
  · exact unchanged (keep_40124d m active pc actual)
  · exact unchanged (keep_401250 m active pc actual)
  · exact unchanged (keep_401253 m active pc actual)

end ProvableZdr.Gate.Proof.Receive
