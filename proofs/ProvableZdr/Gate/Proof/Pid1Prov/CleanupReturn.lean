import ProvableZdr.Gate.Census.Prov.SpillRows
import LinuxUserProofs.Step.Execution
import ProvableZdr.Gate.Contracts.CallSetup.RetOrigin
import ProvableZdr.Gate.Contracts.Reply.PipeWrite
import ProvableZdr.Gate.Contracts.Wire.Syscall
import ProvableZdr.Gate.Proof.Machine.ExtraDefs
import ProvableZdr.Gate.Proof.Machine.ProcessHandlers
import ProvableZdr.Gate.Proof.Sub.Port.AttestEncoderStr
import X86Proofs.Refine.Regions

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86Proofs Census.Prov CallSetup

def cleanupContinuations : List Nat := [0x403a69, 0x405d6e]

private theorem continuationRows : ∀ pc ∈ cleanupContinuations,
    ReleasePC.reached pc = true ∧ pc ∈ sessionIngress ∧
      (sealValues pc = [] ∨ sealValues pc = [sealWord]) ∧
      ∃ caller ∈ cleanupReturnCallers, previousStart pc = some caller ∧
        (sealValues pc = [sealWord] → caller = 0x405d69) := by decide +kernel

/-- The cleanup return keeps the restored session base and, on the long path, the seal word. -/
theorem cleanupRetStep {h s w i u es} (inv : Invariant installed h s w)
    (on : Control.selected s) (live : LiveFrames h s) (aligned : RetAlignedAt h s)
    (ip : s.RIP = 0x400509) (cont : u.RIP.toNat ∈ cleanupContinuations)
    (frame : CleanupReturnFrame h s) (run : Engine.step P s (.run i) = .next u es) :
    HoldsAt gateTable (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u) := by
  have lo : 0x400000 ≤ s.RIP.toNat := by rw [ip]; decide
  have hi : s.RIP.toNat < 0x407000 := by rw [ip]; decide
  have opcode : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 := by rw [ip]; decide +kernel
  obtain ⟨_, _, ext, kept⟩ := AttestEnc.gate_ret_all inv.endpoint.refined.machine on lo hi opcode run
  have active : Control.selected u := by simpa only [Control.selected, ext] using on
  obtain ⟨f, older, head, top⟩ := aligned lo hi opcode
  have member : f ∈ callStack h := head ▸ List.mem_cons_self
  have atHead : (callStack h).head? = some f := by rw [head]; rfl
  have arrived : parentAt u u.RIP := ⟨_, Control.activeContext active.1 active.2, rfl⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, previous, _, _, _, _⟩ :=
    ret_origin_of_slot inv on lo hi opcode run arrived head (live f member) top
  obtain ⟨reached, ingress, values, caller, listed, prev, long⟩ := continuationRows _ cont
  have atCaller : f.edge.before.RIP.toNat = caller := Option.some.inj (previous.symm.trans prev)
  obtain ⟨base, spill⟩ := frame on ip f atHead (atCaller ▸ listed)
  refine sessionIngressLanding (ctx := ThreadContext.capture u) reached ingress
    ((kept .rbx (by decide)).trans base) ?_
  intro fact mem
  change fact ∈ sealValues u.RIP.toNat at mem
  rcases values with noSeal | sealOnly
  · simp [noSeal] at mem
  · rw [sealOnly] at mem
    obtain rfl := List.mem_singleton.mp mem
    have word := spill (atCaller.trans (long sealOnly))
    exact sealWord_iff.mpr ⟨word.1, word.2.1, fun j lt => by
      simpa only [Control.gateByte, ext] using word.2.2 j lt⟩

end ProvableZdr.Gate.Proof.Pid1Prov
