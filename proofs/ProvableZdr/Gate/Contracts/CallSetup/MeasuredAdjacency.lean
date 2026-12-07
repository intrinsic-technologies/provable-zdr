import ProvableZdr.Gate.Contracts.CallSetup.JumpArrival

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs

set_option maxRecDepth 8192

private theorem jmp32_lands {h s i u es pc target} (disp : BitVec 32)
    (m : Control.MachineControl h s) (selected : Control.selected s) (ip : s.RIP = pc)
    (lo : 0x400000 ≤ pc.toNat) (hi : pc.toNat < 0x407000)
    (measured : (JumpForm.jmp32 disp).check pc = true)
    (run : Engine.step P s (.run i) = .next u es) (arrived : parentAt u target) :
    target = (JumpForm.jmp32 disp).target pc := by
  obtain ⟨ext,_,jump | ⟨bad,_⟩⟩ := (JumpForm.jmp32 disp).step m selected (ip ▸ lo) (ip ▸ hi) (ip ▸ measured) run
  · have sel : Control.selected u := by simpa only [Control.selected,ext] using selected
    obtain ⟨ctx,found,addr⟩ := arrived
    cases Option.some.inj ((Control.activeContext sel.1 sel.2).symm.trans found)
    change u.RIP = target at addr
    rw [ip] at jump
    exact addr.symm.trans jump
  · exact Bool.noConfusion (show false = true from bad)

/-- The preceding address in the instruction bitmap is a JMP to gate_stop.
A selected parent at that address cannot fall through to record_phase. -/
theorem start_jump_skips_record {h s i u es} (m : Control.MachineControl h s)
    (selected : Control.selected s) (ip : s.RIP = 0x40000f)
    (run : Engine.step P s (.run i) = .next u es) : ¬ parentAt u 0x400014 := by
  intro arrived
  have dest := jmp32_lands 0x6f m selected ip (by decide) (by decide) (by decide +kernel) run arrived
  exact (by decide : (0x400014 : BitVec 64) ≠ (JumpForm.jmp32 0x6f).target 0x40000f) dest

end ProvableZdr.Gate.Proof.CallSetup
