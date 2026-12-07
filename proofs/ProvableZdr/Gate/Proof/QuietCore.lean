import ProvableZdr.Gate.Proof.SessionStepEffect
import ProvableZdr.Gate.Proof.Skeleton.Zdr

/-!
# Quiet effects from per-edge session facts

`quietEffectOfCore` (from the compiled prototype `Checks/QuietSession.lean`) turns a per-edge
supplier of `SessionStepFacts`, which may query the quiet facts of strictly earlier edges
(`PriorQuiet`), into the public `QuietEffect`. Sorry-free.
-/

namespace ProvableZdr.Gate.Proof.QuietCore
open Spec Spec.Gate LinuxUser

theorem keptPlan {h : List Edge} {e : Edge} (w : Cursor)
    (out : e.events.filterMap installed.vsock.output = []) :
    planned installed (h ++ [e]) w = planned installed h w := by
  simp [planned, framesAt, sessionFrames, vsockOut, out]

/-- The one-edge obligations at the exact source cursor. -/
def QuietFactsAt (h : List Edge) (e : Edge) : Prop :=
  ∀ {w}, Invariant installed h e.before w → MachineInv e.before → MachineInv e.after →
    Engine.step P e.before e.decision = .next e.after e.events →
    NoEmission h e.before e.decision e.after e.events →
    CutArrival h e.before e.decision e.after e.events w → SessionStepFacts h w e

def PriorQuiet (h : List Edge) : Prop :=
  ∀ {pre e tail}, h = pre ++ e :: tail → QuietFactsAt pre e

/-- An implementation of core may query the recorded edges strictly before the current one. -/
theorem quietEffectOfCore (core : ∀ {h e}, PriorQuiet h → QuietFactsAt h e) : QuietEffect := by
  have allAt (n : Nat) : ∀ {h : List Edge} {e : Edge}, h.length = n → QuietFactsAt h e := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro h e size
      apply core
      intro pre earlier tail split
      have smaller : pre.length < n := by rw [← size, split]; simp
      intro w
      exact ih pre.length smaller (e := earlier) rfl (w := w)
  intro h s w d u es inv mi target step quiet cut
  let e := Edge.mk s d u es
  have facts := allAt h.length (e := e) rfl inv mi target step quiet cut
  obtain ⟨out, nsm, sources, sockets, mon⟩ := quiet
  refine ⟨SessionStepEffect inv mi (fun _ _ _ => target) step out nsm sources sockets
    ?_ ?_ ?_ ?_ ((cut inv.endpoint.memory).sendPending) cut facts
      (fun plan => .silent plan (by rw [mon])),
    keptPlan (e := e) w out, congrArg Prod.fst nsm⟩
  · rw [mon]
  · rw [mon]
  · rw [mon]
  · rw [mon]; exact inv.endpoint.monitor

end ProvableZdr.Gate.Proof.QuietCore
