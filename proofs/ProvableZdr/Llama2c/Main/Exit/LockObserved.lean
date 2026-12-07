import ProvableZdr.Llama2c.Main.Exit.Syscall

namespace ProvableZdr.Llama2c.Main.Exit
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.CallLegs
set_option maxRecDepth 24000
set_option maxHeartbeats 1900000

/-- The single exceptional instruction in the exit prologue compares the linked exit lock. -/
noncomputable def shutdownDecode (pc : BitVec 64) :=
  Startup.Instruction.ordinary pc || pc == 0x401051

private def cmpxchg : Except String X86.Syntax.Form → Bool
  | .ok .CMPXCHG_LOCK_MEMv_GPRv => true
  | _ => false

private theorem fromCmpxchg {d} (h : cmpxchg d = true) : d = .ok .CMPXCHG_LOCK_MEMv_GPRv := by
  unfold cmpxchg at h
  split at h <;> first | rfl | contradiction

private theorem lockSelected : X86.Decode.selectForm features64 (Startup.Instruction.window 0x401051) =
    .ok .CMPXCHG_LOCK_MEMv_GPRv := by
  have good : cmpxchg (X86.Decode.selectForm features64 (Startup.Instruction.window 0x401051)) = true := by
    delta X86.Decode.selectForm X86.Syntax.Form.ofNames
    simp only [←Array.findSome?_toList]
    decide +kernel
  exact fromCmpxchg good

theorem shutdownObserved {l : Launch} {x : State Img.image} {u pc} (ag : Agrees Img.instrs.lifting x)
    (run : Running x l.tid u) (at_ : Thread.pc Img.image u = some pc)
    (lo : 0x401000 ≤ pc.toNat) (hi : pc.toNat+15 ≤ 0x401000+69718)
    (clean : shutdownDecode pc = true) (inputs : StepInputs) : Observed l x.machine (.run inputs) := by
  rcases Bool.or_eq_true_iff.mp clean with ordinary | lock
  · exact ordinaryObserved ag run at_ lo hi ordinary inputs
  obtain rfl := beq_iff_eq.mp lock
  obtain ⟨actual,bytes⟩ := Startup.Instruction.fetch ag run
  have pc := Option.some.inj (actual.symm.trans at_)
  have window := bytes (pc ▸ lo) (pc ▸ hi)
  rw [pc] at window
  refine ⟨by simp [Composition.callAt],?_⟩
  intro q mem
  obtain rfl := List.mem_singleton.mp mem
  refine ⟨.CMPXCHG_LOCK_MEMv_GPRv,window ▸ lockSelected,?_⟩
  unfold AllowedIn allowedAt lockRuleAllows
  rw [window,pc]
  have operand : ∀ regs, lockedAccess? .CMPXCHG_LOCK_MEMv_GPRv (Startup.Instruction.window 0x401051) regs 0x401051 =
      some (0x417328,4) := by intro regs; rfl
  rw [operand]
  decide +kernel

end ProvableZdr.Llama2c.Main.Exit
