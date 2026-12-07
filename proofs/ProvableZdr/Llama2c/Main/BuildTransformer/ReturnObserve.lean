import ProvableZdr.Llama2c.Main.BuildTransformer.ReturnCursor
import ProvableZdr.Llama2c.Main.Startup.InstructionFetch
import ProvableZdr.Llama2c.CallLegs.Turn

namespace ProvableZdr.Llama2c.Composition.CheckpointReturn
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c Concrete CallLegs Spec Spec.Llama2c
open ProvableZdr.Llama2c.Main.Startup

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

private theorem clean : ∀ j : Fin 8, Instruction.ordinary (epiloguePC j) = true := by
  delta Instruction.ordinary X86.Decode.selectForm X86.Syntax.Form.ofNames
  simp only [← Array.findSome?_toList]
  decide +kernel

theorem Cursor.observed {l ds turns x j t i} (c : Cursor l ds turns Img.instrs x j t)
    (less : j < 8) : Observed l x.machine (.run i) := by
  have bounds := c.range less
  have word := (Instruction.fetch c.agree c.run).2 (by change 0x401000 ≤ x.machine.RIP.toNat; omega)
    (by change x.machine.RIP.toNat + 15 ≤ 0x401000 + 69718; omega)
  have window : fetchBytes x.machine = Instruction.window (epiloguePC j) := by
    change fetchBytes x.machine = Instruction.window x.machine.RIP at word
    rwa [c.rip less] at word
  have ok := clean ⟨j, less⟩
  change Instruction.cleanForm (X86.Decode.selectForm features64 (Instruction.window (epiloguePC j))) = true at ok
  rw [← window] at ok
  cases form : X86.Decode.selectForm features64 (fetchBytes x.machine) with
  | error _ => rw [form] at ok; contradiction
  | ok f =>
    rw [form] at ok
    have good : (!Forbidden f) = true := ok
    refine ⟨by simp [callAt], ?_⟩
    intro q member
    have eq := List.mem_singleton.mp member
    subst q
    exact ⟨f,form,by simp only [AllowedIn,allowedAt,good,Bool.true_or]⟩

end ProvableZdr.Llama2c.Composition.CheckpointReturn
