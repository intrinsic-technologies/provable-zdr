import ProvableZdr.Gate.Contracts.CallSetup.EffectRows
import ProvableZdr.Gate.Contracts.CallSetup.Joint

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge X86 X86Proofs X86.UserProcess X86Proofs.Lift CallSetup

def attestMainPC (j : Nat) : BitVec 64 :=
  ([0x400d32,0x400d39,0x400d40,0x400d45,0x400d48] : List (BitVec 64)).getD j 0

local macro "attest_main " pc:num "," bytes:term "," idx:num "," depth:num "," step:term "," precise:term : term =>
  `(GateEffectSite.ofModels $pc $bytes
    ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,74,$idx,Img.Fn.f_400980.b74 Img.place_f_400980⟩
    (fun t p => StepEffectAt.of_model $step t p) (fun t p => StepExactAt.of_model $precise t p)
    (by kernel_rfl)
    (by apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections])
          ($pc - 0x400000) (List.length $bytes) <;> decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel)
    (by intro s g; exact lifted_pre g,$depth) (by intro s; rfl))

private noncomputable def mainRow : Fin 4 → GateEffectSite
  | 0 => attest_main 0x400d32,[0x48,0xc7,0xc7,0x40,0xe0,0x44,0x00],197,1,
      (mov_r64_imm32_effect_step 0x400d32 0x48 0xc7 (by decide) (by decide) (by decide) 0x44e040),
      (mov_r64_imm32_effect_exact 0x400d32 0x48 0xc7 (by decide) (by decide) (by decide) 0x44e040)
  | 1 => attest_main 0x400d39,[0x48,0xc7,0xc6,0x08,0xe0,0x44,0x00],198,3,
      (mov_r64_imm32_effect_step 0x400d39 0x48 0xc6 (by decide) (by decide) (by decide) 0x44e008),
      (mov_r64_imm32_effect_exact 0x400d39 0x48 0xc6 (by decide) (by decide) (by decide) 0x44e008)
  | 2 => attest_main 0x400d40,[0xba,0x01,0x00,0x00,0x00],199,5,
      (mov_r32_imm32_effect_step 0x400d40 0xba (by decide) 1),
      (mov_r32_imm32_effect_exact 0x400d40 0xba (by decide) 1)
  | 3 => attest_main 0x400d45,[0x4c,0x89,0xf1],200,7,
      (mov_r64_r64_effect_step 0x400d45 0x4c 0xf1 (by decide) (by decide)),
      (mov_r64_r64_effect_exact 0x400d45 0x4c 0xf1 (by decide) (by decide))

/-- Each of the four caller instructions advances the actual user PC.
The first loads SESSION, and the next three retain it through the CALL. -/
theorem attest_main_session_progress (j : Fin 4) {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (pc : s.RIP = attestMainPC j)
    (run : Engine.step P s (.run i) = .next u es) :
    KernelTables s u ∧ u.RIP = attestMainPC (j.val+1) ∧
      u.regValue .rdi = (if j = 0 then 0x44e040 else s.regValue .rdi) := by
  have eq : (mainRow j).pc = attestMainPC j := by
    match j with | 0 | 1 | 2 | 3 => rfl
  obtain ⟨held,ext⟩ := (mainRow j).step m active (pc.trans eq.symm) run
  refine ⟨by unfold KernelTables; rw [ext],?_,?_⟩
  · match j with | 0 | 1 | 2 | 3 => exact held.rip
  · match j with
    | 0 => exact held.writes
    | 1 | 2 | 3 => exact held.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl

/-- The four setup instructions retain PID 1 as the running user task. -/
theorem attest_main_selected_next (j : Fin 4) {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (pc : s.RIP = attestMainPC j) (run : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = attestMainPC (j.val+1) := by
  obtain ⟨tables,rip,_⟩ := attest_main_session_progress j m active pc run
  have current := tables.project KernelData.current (fun _ _ => rfl)
  have task := tables.project (fun k => k.task? pid1) (fun _ _ => rfl)
  exact ⟨⟨current.trans active.1,task ▸ active.2⟩,rip⟩

end ProvableZdr.Gate.Proof.Receive
