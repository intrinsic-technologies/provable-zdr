import ProvableZdr.Llama2c.Main.Startup.InstructionCRT
import ProvableZdr.Llama2c.Main.Startup.InstructionHalt
import ProvableZdr.Llama2c.Main.Startup.StatusScope

namespace ProvableZdr.Llama2c.Main.Startup.Instruction
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img
open ProvableZdr.Spec (features64 fetchBytes)
open ProvableZdr.Spec.Llama2c (AllowedIn)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option Elab.async false

private theorem libc : checked ⟨Fn.__init_libc.fn,place___init_libc⟩ haltSites=true := by decode_sites
private theorem tls : checked ⟨Fn.__init_tls.fn,place___init_tls⟩ haltSites=true := by decode_sites
private theorem copyBytes : checked ⟨Fn.memcpy.fn,place_memcpy⟩=true := by decode_sites

/-- The accepted engine step at every productive running position of the
    initializer has a decoded form permitted by the frozen specification. -/
theorem initAllowed {x : State Img.image} {tid t y inputs}
    (ag : Agrees Img.instrs.lifting x) (run : Running x tid t) (names : t.fn∈Status.Scope.names)
    (sys : Mallocng.HeapSys x.machine.external) (actual : Engine.step Spec.P x.machine (.run inputs)=.next y []) :
    ∃ f, X86.Decode.selectForm features64 (fetchBytes x.machine)=.ok f ∧ AllowedIn x.machine f := by
  simp only [Status.Scope.names,List.mem_cons,List.not_mem_nil,or_false] at names
  rcases names with h|h|h|h|h|h
  · exact allowedAtEntry (e:=⟨Fn.__init_libc.fn,place___init_libc⟩) ag run (by rw [h]; rfl) libc (avoidsHalt ag run sys actual)
  · exact allowedAtEntry (e:=⟨Fn.__init_tls.fn,place___init_tls⟩) ag run (by rw [h]; rfl) tls (avoidsHalt ag run sys actual)
  · exact crtAllowed ag run (by simp [h])
  · exact crtAllowed ag run (by simp [h])
  · exact allowedAtEntry (e:=⟨Fn.memcpy.fn,place_memcpy⟩) (skip:=[]) ag run (by rw [h]; rfl) copyBytes (by simp)
  · exact crtAllowed ag run (by simp [h])

end ProvableZdr.Llama2c.Main.Startup.Instruction
