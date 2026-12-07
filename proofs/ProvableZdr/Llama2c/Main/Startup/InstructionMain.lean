import ProvableZdr.Llama2c.Main.Startup.InstructionSites

namespace ProvableZdr.Llama2c.Main.Startup.Instruction
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img
open ProvableZdr.Spec (features64 fetchBytes)
open ProvableZdr.Spec.Llama2c (AllowedIn)
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem mainSites : checked ⟨Fn.main.fn,place_main⟩=true := by decode_sites

/-- The instruction at every lifted main PC satisfies the frozen decoder rule. -/
theorem mainAllowed {x : State Img.image} {tid t}
    (ag : Agrees Img.instrs.lifting x) (run : Running x tid t) (fn : t.fn="main") :
    ∃ f, X86.Decode.selectForm features64 (fetchBytes x.machine)=.ok f ∧ AllowedIn x.machine f :=
  allowedAtEntry ag run (by rw [fn]; rfl) mainSites (by simp)

private theorem strlenSites : checked ⟨Fn.strlen.fn,place_strlen⟩=true := by decode_sites

theorem strlenAllowed {x : State Img.image} {tid t}
    (ag : Agrees Img.instrs.lifting x) (run : Running x tid t) (fn : t.fn="strlen") :
    ∃ f, X86.Decode.selectForm features64 (fetchBytes x.machine)=.ok f ∧ AllowedIn x.machine f :=
  allowedAtEntry ag run (by rw [fn]; rfl) strlenSites (by simp)

end ProvableZdr.Llama2c.Main.Startup.Instruction
