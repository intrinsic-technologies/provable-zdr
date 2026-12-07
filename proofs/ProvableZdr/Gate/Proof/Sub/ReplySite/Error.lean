import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseMonitor
import ProvableZdr.Gate.Contracts.Cleanup.Monitor
import ProvableZdr.Gate.Proof.Sub.ReplySite.WaitingAtCopy

namespace ProvableZdr.Gate.Proof.Sub.ReplySite
open Spec Spec.Gate LinuxUser Contracts.Wire

theorem observe_error {s u : KernelState} {answers : List Syscalls.Answer} (a : Monitor)
    {args : Syscalls.RawArguments} {n : Int}
    (call : (Edge.mk s (.reply answers) u []).call = some ⟨pid1, 230, args, some n⟩)
    (neg : n < 0) (clock : args.arg1 = 1) (absolute : args.arg2 = 1)
    (same : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests)
    {j q t killAt due k i f} (active : a.active = some j) (attempt : a.attempts[j]? = some q)
    (start : q.t = some t) (deadlines : requestDeadlines t a.session.lifetimeMs = some (killAt, due))
    (requested : timespec s args.arg3 = some due) (waiting : a.session.phase = .waitingToReply k i due f) :
    observe installed a ⟨s, .reply answers, u, []⟩ =
      (if n = -4 then a else {a with session := step a.session .fatal}) := by
  let e := Edge.mk s (.reply answers) u []
  have ns := nsm_silent (e := e) same
  dsimp only [e] at ns
  have nz : n ≠ 0 := by omega
  have truncating := SealSite.fatal_waiting waiting
  unfold observe
  simp only [call, ns, List.filterMap_nil, List.forIn'_nil, List.isEmpty_nil, active, attempt,
    waiting, Id.run, pure, bind, forIn, Option.bind_some, Option.bind_none, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  simp
  conv => lhs; whnf
  simp only [start, deadlines, requested, clock, absolute, waiting, bne_self_eq_false,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  by_cases intr : n = -4
  · simp [intr, pure]
  · simp [intr, nz]
    change (let sess := step a.session .fatal
            let updated := {a with session := sess}
            (match a.session.phase with | .sending .. => _ | _ => _) : Monitor) = _
    rw [waiting]
    change (match (step a.session .fatal).phase with | .starting .. => _ | _ => _) = _
    rw [truncating]
    simp [pure, active]


end ProvableZdr.Gate.Proof.Sub.ReplySite
