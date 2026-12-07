import ProvableZdr.Gate.Contracts.Wire.MainStoreRun

namespace ProvableZdr.Gate.Proof.GateCase
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess

/-- The committing instruction writes precisely the word held in RAX to
the modeled counter slot, and the successor can read that word back. -/
theorem reply_counter_committed {h s w} (inv : Invariant installed h s w)
    (active : gateUser s) (pc : s.RIP = 0x400fa2) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = 0x400fa9 ∧
      memLoad u.external 0x5510d0 64 = s.regValue .rax := by
  obtain ⟨u,run,_,next,_,frame⟩ := MainRipStore.at400fa2.run inv active pc i
  refine ⟨u,run,next,?_⟩
  rw [pc] at frame
  have word : (applyWrites s (writesAt 0x400fa2 (attemptState s i.bits)
      MainRipStore.at400fa2.location.body)).external = memStore s.external 0x5510d0 (s.regValue .rax) := by
    kernel_rfl
  rw [frame,word]
  exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _
    (MainRipStore.at400fa2.writable inv.endpoint.refined.machine.images
      inv.endpoint.refined.machine.privateWrites active)

end ProvableZdr.Gate.Proof.GateCase
