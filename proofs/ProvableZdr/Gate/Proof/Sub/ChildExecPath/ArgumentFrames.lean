import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ArgumentRows
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.LimitRegisters

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Extra Extra.ChildTrack

/-- Register-only edges have one check for the initialized stack prefix and each live pointer. -/
theorem ArgRow.frame {s u tid r q} (old : ArgRow s tid r)
    (depth : argvDepth q.pc ≤ argvDepth r.pc)
    (read : ∀ j : Fin 13, ∀ k : Fin 8, taskByte u tid (slotAddress j+k.val) = taskByte s tid (slotAddress j+k.val))
    (argv : q.pc ∈ argvUses → r.pc ∈ argvUses ∧ q.ctx.get .rsi = r.ctx.get .rsi)
    (env : q.pc ∈ envUses → q.ctx.get .rdx = 0x4070d8 ∨ (r.pc ∈ envUses ∧ q.ctx.get .rdx = r.ctx.get .rdx)) :
    ArgRow u tid q := by
  refine ⟨fun j bound k hk => (read j ⟨k,by simpa [leBytes] using hk⟩).trans (old.slots j (Nat.lt_of_lt_of_le bound depth) k hk),?_,?_⟩
  · intro h; obtain ⟨was,keep⟩ := argv h; exact keep.trans (old.argv was)
  · intro h; rcases env h with now | ⟨was,keep⟩; exact now; exact keep.trans (old.env was)

theorem ArgRow.line {s u : KernelState} {tid addr site} (found : wrapperLine? addr = some site)
    (old : ArgRow s tid (Extra.ChildTrack.live s)) (pc : s.RIP.toNat = addr)
    (same : u.external = s.external) (rip : u.RIP = site.next) (i : StepInputs)
    (eff : (site.row.effect (attemptState s i.bits)).Holds s u) : ArgRow u tid (Extra.ChildTrack.live u) := by
  apply old.frame
  · change argvDepth u.RIP.toNat ≤ argvDepth s.RIP.toNat
    rw [pc,rip]
    unfold wrapperLine? at found
    split at found <;> cases found <;> decide +kernel
  · intro j k; simp only [taskByte,same]
  · change u.RIP.toNat ∈ argvUses → s.RIP.toNat ∈ argvUses ∧ _
    rw [pc,rip]; intro use
    unfold wrapperLine? at found
    split at found <;> cases found <;> first
      | exact absurd use (by decide +kernel)
      | exact ⟨by decide +kernel,eff.agrees.agree (.reg 6) (of_decide_eq_true rfl) rfl⟩
  · change u.RIP.toNat ∈ envUses → _ ∨ (s.RIP.toNat ∈ envUses ∧ _)
    rw [pc,rip]; intro use
    unfold wrapperLine? at found
    split at found <;> cases found <;> first
      | exact absurd use (by decide +kernel)
      | exact .inl eff.writes
      | exact .inr ⟨by decide +kernel,eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl⟩

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
