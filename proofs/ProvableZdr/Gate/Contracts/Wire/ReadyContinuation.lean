import ProvableZdr.Gate.Contracts.Wire.FirstReadyBlocked
import ProvableZdr.Gate.Contracts.Wire.ReadyMachine
import ProvableZdr.Gate.Contracts.Wire.KillHistory
import ProvableZdr.Gate.Contracts.Wire.SocketRoute
import ProvableZdr.Gate.Contracts.Wire.ReturningPacket

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

/-- Returning from a resumed write leaves PID 1 parked at its measured RET. -/
theorem ready_resumed_ret_machine {h w s u d es value packets}
    (inv : Invariant installed h s w) (frame : PacketKernelUpdate s u)
    (handler : ReturningHandler s 0x400170 value packets d)
    (notReply : ∀ answers, d ≠ .reply answers)
    (step : Engine.step P s d = .next u es) : Control.MachineControl (h ++ [⟨s,d,u,es⟩]) u := by
  cases handler with
  | reply => exact (notReply _ rfl).elim
  | @resume answers r task entry ran away found phase saved emitted =>
    obtain ⟨rfl,_⟩ := accepted_resume_state ran step
    apply ready_away_machine inv frame away
    · intro ctx live
      simp [Control.scrubContext,found,phase] at live
      subst ctx
      exact saved
    · rintro (⟨ctx,live,site⟩ | ⟨other,ent,lookup,pending,_⟩)
      · simp [Control.scrubContext,found,phase] at live
        subst ctx
        have pc : (entry.complete value).RIP = 0x400170 := saved
        rw [pc] at site
        exact (by decide : ¬((0x400170 : BitVec 64) = 0x4000a7 ∨ (0x400170 : BitVec 64).toNat ∈ ReleasePC.pauseLoop)) site
      · obtain rfl := Option.some.inj (found.symm.trans lookup)
        rw [phase] at pending
        rcases pending with sys | pause
        · cases sys
        · cases pause

end ProvableZdr.Gate.Contracts.Wire
