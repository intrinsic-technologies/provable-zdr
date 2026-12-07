import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentKill
import ProvableZdr.Gate.Proof.Pid1Prov.Wait4Rows

namespace ProvableZdr.Gate.Proof.QuietRest.ParentKill
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude
open CallSetup Pid1Prov.Wait4Selector Sub.Pid1FdSources

private theorem lane_of_call {pc : Nat} (mem : pc ∈ ReleasePC.killCalls) :
    ∃ lane : Lane, pc = lane.kill := by
  simp only [ReleasePC.killCalls, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact ⟨.request, rfl⟩
  · exact ⟨.cleanup, rfl⟩
  · exact ⟨.collect, rfl⟩
  · exact ⟨.failure, rfl⟩

set_option maxRecDepth 16384 in
private theorem incoming_move (lane : Lane) : incomingOnly lane.kill [lane.move] = true := by
  cases lane <;> decide +kernel

/-- Every first arrival at a kill CALL is the lane's register move. -/
theorem arrival {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (sel : Control.selected u) (call : u.RIP.toNat ∈ ReleasePC.killCalls) :
    ∃ lane : Lane, s.RIP.toNat = lane.move ∧ u.RIP.toNat = lane.kill ∧
      u.regValue .rdi = s.regValue lane.carrier := by
  obtain ⟨lane, ip⟩ := lane_of_call call
  have prev : s.RIP.toNat = lane.move := by
    apply List.mem_singleton.mp
    apply own_from inv (parts_of_src src) on step (Control.activeContext sel.1 sel.2)
    change incomingOnly u.RIP.toNat _ = true
    rw [ip]
    exact incoming_move lane
  have reg := seed lane inv.endpoint.refined.machine on (by rw [← prev]; simp) step .rdi
  exact ⟨lane, prev, ip, by simpa [RegisterSource.value] using reg⟩

/-- The two kill guards follow once the active attempt is identified at the MOV sources. -/
theorem ctx_of_moves {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (target : MachineInv u) (step : Engine.step P s d = .next u es)
    (instruction : parentInstruction ⟨s,d,u,es⟩ ≠ none) (sel : Control.selected u)
    (moves : ∀ lane : Lane, Control.selected s → s.RIP.toNat = lane.move →
      ActiveKillTarget installed h s (s.regValue lane.carrier)) :
    KillCtx (h ++ [⟨s,d,u,es⟩]) u (ThreadContext.capture u) := by
  refine ⟨?_, syscall inv src target step instruction sel⟩
  intro call
  obtain ⟨addr, observed⟩ := Option.ne_none_iff_exists'.mp instruction
  obtain ⟨i, decision, on, _⟩ := parentInstruction_source observed
  change d = .run i at decision
  subst d
  obtain ⟨lane, prev, _, arg⟩ := arrival inv src on step sel call
  change ActiveKillTarget _ _ _ (u.regValue .rdi)
  rw [arg]
  exact user_target inv src target on step (moves lane on prev)

end ProvableZdr.Gate.Proof.QuietRest.ParentKill
