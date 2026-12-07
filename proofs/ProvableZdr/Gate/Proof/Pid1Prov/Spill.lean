import ProvableZdr.Gate.Census.Prov.Facts
import ProvableZdr.Gate.Census.Rows.F4011a0P10
import ProvableZdr.Gate.Census.Rows.F4011a0P18
import ProvableZdr.Gate.Census.Rows.F4011a0P19
import ProvableZdr.Gate.Census.Prov.WordMemory
import ProvableZdr.Gate.Proof.Machine.Defs

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Machine
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open CallSetup Census Census.Prov CryptoBridge

abbrev sessionSpill := Control.phaseSP + 0x5e0

private theorem fixedSP {h s pc} (m : Control.MachineControl h s)
    (active : Control.selected s) (atPC : s.RIP = pc)
    (bounds : (0x4011b1 ≤ pc.toNat ∧ pc.toNat ≤ 0x4057e4) ∨
      (0x4057f6 ≤ pc.toNat ∧ pc.toNat < 0x405e1f)) :
    s.regValue .rsp = 0x4479d0 :=
  BitVec.toNat_inj.mp (m.dispatcher.stack _ (Control.activeContext active.1 active.2)
    (by rw [show (ThreadContext.capture s).RIP = pc from atPC]; exact bounds))

/-- The saved value comes from the actual pre-store RBX. -/
theorem spill_store {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x403920) (step : Engine.step P s (.run i) = .next u es) :
    WordAt u sessionSpill (s.regValue .rbx).toNat := by
  obtain ⟨effect, backing, ext⟩ := F4011a0P10.row403920.step m active atPC step
  have sp := fixedSP m active atPC (by decide)
  have write : memLoad u.external (s.regValue .rsp + 0x5e0) 64 = s.regValue .rbx := effect.writes
  rw [sp] at write
  exact WordAt.of_bss_load (addr := 0x447fb0) m active (by rw [ext]) (by decide) (by decide) write

/-- The reload reconstructs all eight bytes of the original word. -/
theorem spill_reload {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x405cf9) (step : Engine.step P s (.run i) = .next u es)
    {v : BitVec 64} (word : WordAt s sessionSpill v.toNat) : u.regValue .rbx = v := by
  have effect := (F4011a0P19.row405cf9.step m active atPC step).1
  have sp := fixedSP m active atPC (by decide)
  have load : u.regValue .rbx = memLoad s.external (s.regValue .rsp + 0x5e0) 64 := effect.writes
  rw [load, sp]
  exact WordAt.memLoad_eq (addr := 0x447fb0) active word

end ProvableZdr.Gate.Proof.Pid1Prov
