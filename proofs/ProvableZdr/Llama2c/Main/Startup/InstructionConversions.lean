import ProvableZdr.Llama2c.Main.Startup.InstructionMain
import ProvableZdr.Llama2c.Main.RestrictedAtof

namespace ProvableZdr.Llama2c.Main.Startup.Instruction
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img
open ProvableZdr.Spec (features64 fetchBytes)
open ProvableZdr.Spec.Llama2c (AllowedIn)
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
set_option Elab.async false

private theorem atoiSites : checked ⟨Fn.atoi.fn,place_atoi⟩=true := by decode_sites
private theorem atofSites : checked ⟨Fn.atof.fn,place_atof⟩=true := by decode_sites
private theorem strtodSites : checked ⟨Fn.strtod.fn,place_strtod⟩=true := by decode_sites
private theorem strtoxSites : checked ⟨Fn.strtox.fn,place_strtox⟩=true := by decode_sites
private theorem shlimSites : checked ⟨Fn.__shlim.fn,place___shlim⟩=true := by decode_sites
private theorem floatscanSites : checked ⟨Fn.__floatscan.fn,place___floatscan⟩=true := by decode_long_sites
private theorem decfloatSites : checked ⟨Fn.decfloat.fn,place_decfloat⟩=true := by decode_long_sites

/-- Every linked instruction of the release string and number conversions
    satisfies the decoder condition at the physical machine's current RIP. -/
theorem parserAllowed {x : State Img.image} {tid t}
    (ag : Agrees Img.instrs.lifting x) (run : Running x tid t) (member : t.fn∈parserFns) :
    ∃ f, X86.Decode.selectForm features64 (fetchBytes x.machine)=.ok f ∧ AllowedIn x.machine f := by
  simp only [parserFns,Musl.Fmt.Cuts.chain,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with h|h|h|h|h|h|h|h|h
  · exact mainAllowed ag run h
  · exact strlenAllowed ag run h
  · exact allowedAtEntry ag run (by rw [h]; rfl) atoiSites (by simp)
  · exact allowedAtEntry ag run (by rw [h]; rfl) atofSites (by simp)
  · exact allowedAtEntry ag run (by rw [h]; rfl) strtodSites (by simp)
  · exact allowedAtEntry ag run (by rw [h]; rfl) strtoxSites (by simp)
  · exact allowedAtEntry ag run (by rw [h]; rfl) shlimSites (by simp)
  · exact allowedAtEntry ag run (by rw [h]; rfl) floatscanSites (by simp)
  · exact allowedAtEntry ag run (by rw [h]; rfl) decfloatSites (by simp)

end ProvableZdr.Llama2c.Main.Startup.Instruction
