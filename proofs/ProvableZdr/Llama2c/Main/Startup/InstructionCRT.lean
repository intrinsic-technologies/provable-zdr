import ProvableZdr.Llama2c.Main.Startup.InstructionSites

namespace ProvableZdr.Llama2c.Main.Startup.Instruction
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img
open ProvableZdr.Spec (features64 fetchBytes)
open ProvableZdr.Spec.Llama2c (AllowedIn)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option Elab.async false

private theorem start : checked ⟨Fn._start.fn,place__start⟩=true := by decode_sites
private theorem startC : checked ⟨Fn._start_c.fn,place__start_c⟩=true := by decode_sites
private theorem startMain : checked ⟨Fn.__libc_start_main.fn,place___libc_start_main⟩=true := by decode_sites
private theorem stage2 : checked ⟨Fn.libc_start_main_stage2.fn,place_libc_start_main_stage2⟩=true := by decode_sites
private theorem copy : checked ⟨Fn.__copy_tls.fn,place___copy_tls⟩=true := by decode_sites
private theorem ssp : checked ⟨Fn.__init_ssp.fn,place___init_ssp⟩=true := by decode_sites
private theorem area : checked ⟨Musl.SetThreadArea.Generated.Fn.__set_thread_area.fn,place___set_thread_area⟩=true := by decode_sites

/-- Every fetched instruction in these CRT and TLS functions, including the
    arch_prctl instruction, satisfies the release's instruction rule. -/
theorem crtAllowed {x : State Img.image} {tid t}
    (ag : Agrees Img.instrs.lifting x) (run : Running x tid t)
    (fn : t.fn∈["_start","_start_c","__libc_start_main","libc_start_main_stage2","__copy_tls","__init_ssp","__set_thread_area"]) :
    ∃ f, X86.Decode.selectForm features64 (fetchBytes x.machine)=.ok f ∧ AllowedIn x.machine f := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at fn
  rcases fn with h|h|h|h|h|h|h
  · exact allowedAtEntry (e:=⟨Fn._start.fn,place__start⟩) (skip:=[]) ag run (by rw [h]; rfl) start (by simp)
  · exact allowedAtEntry (e:=⟨Fn._start_c.fn,place__start_c⟩) (skip:=[]) ag run (by rw [h]; rfl) startC (by simp)
  · exact allowedAtEntry (e:=⟨Fn.__libc_start_main.fn,place___libc_start_main⟩) (skip:=[]) ag run (by rw [h]; rfl) startMain (by simp)
  · exact allowedAtEntry (e:=⟨Fn.libc_start_main_stage2.fn,place_libc_start_main_stage2⟩) (skip:=[]) ag run (by rw [h]; rfl) stage2 (by simp)
  · exact allowedAtEntry (e:=⟨Fn.__copy_tls.fn,place___copy_tls⟩) (skip:=[]) ag run (by rw [h]; rfl) copy (by simp)
  · exact allowedAtEntry (e:=⟨Fn.__init_ssp.fn,place___init_ssp⟩) (skip:=[]) ag run (by rw [h]; rfl) ssp (by simp)
  · exact allowedAtEntry (e:=⟨Musl.SetThreadArea.Generated.Fn.__set_thread_area.fn,place___set_thread_area⟩) (skip:=[]) ag run (by rw [h]; rfl) area (by simp)

end ProvableZdr.Llama2c.Main.Startup.Instruction
