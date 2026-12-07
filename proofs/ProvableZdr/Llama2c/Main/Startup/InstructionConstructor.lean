import ProvableZdr.Llama2c.Main.Startup.InstructionCRT
import ProvableZdr.Llama2c.Main.Startup.ConstructorCallback

namespace ProvableZdr.Llama2c.Main.Startup.Instruction
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img
open ProvableZdr.Spec (features64 fetchBytes)
open ProvableZdr.Spec.Llama2c (AllowedIn)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option Elab.async false

private theorem ctor : checked ⟨Fn.__libc_start_init.fn,place___libc_start_init⟩=true := by decode_sites
private theorem init : checked ⟨Fn._init.fn,place__init⟩=true := by decode_sites
private theorem dummy : checked ⟨Fn.frame_dummy.fn,place_frame_dummy⟩=true := by decode_sites
private theorem clone : checked ⟨Fn.register_tm_clones.fn,place_register_tm_clones⟩=true := by decode_sites

/-- Every instruction of the constructor path meets the physical decode rule. -/
theorem constructorAllowed {x : State Img.image} {tid t} (ag : Agrees Img.instrs.lifting x) (run : Running x tid t)
    (fn : t.fn∈Constructor.names) :
    ∃ f, X86.Decode.selectForm features64 (fetchBytes x.machine)=.ok f ∧ AllowedIn x.machine f := by
  simp only [Constructor.names,List.mem_cons,List.not_mem_nil,or_false] at fn
  rcases fn with stage|h|h|h|h
  · exact crtAllowed ag run (by simp [stage])
  · exact allowedAtEntry ag run (by rw [h]; rfl) ctor (by simp)
  · exact allowedAtEntry ag run (by rw [h]; rfl) init (by simp)
  · exact allowedAtEntry ag run (by rw [h]; rfl) dummy (by simp)
  · exact allowedAtEntry ag run (by rw [h]; rfl) clone (by simp)

end ProvableZdr.Llama2c.Main.Startup.Instruction
