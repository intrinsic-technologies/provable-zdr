import ProvableZdr.Gate.Contracts.Reply.MonitorWindow
import ProvableZdr.Gate.Proof.Invariant

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser

/-- A completed PID-1 pipe2 needs the monitor's starting phase. Socket observations
on this edge preserve the session, and a pipe2 cannot supply an NSM reply. -/
private theorem pipe2_starting {a : Monitor} {e : Edge} {c : Call} {v : Int}
    (valid : (observe installed a e).valid = true)
    (call : e.call = some c) (who : c.tid = pid1) (nr : c.nr = 293)
    (returned : c.result = some v) : ∃ keys j, a.session.phase = .starting keys j := by
  rcases Contracts.Reply.observe_call_gen installed a e call who (by simp [nr]) with
    bad | ⟨b, i, q, mid, _, _, _, ⟨none, _⟩ | ⟨n, _, result⟩⟩
  · rw [bad] at valid
    contradiction
  · rw [none] at returned
    contradiction
  · have same := (mid.quiet (Contracts.Reply.nsm_quiet call (by omega))).2
    rw [result, Contracts.Attempt.requestStep_def] at valid
    rw [nr] at valid
    cases ph : b.session.phase <;> simp [ph, Id.run, pure] at valid
    exact ⟨_, _, same ▸ ph⟩

/-- Once the clock has overflowed, no later recorded edge completes a PID-1
pipe2 with a return value. In particular, no subsequent teardown suffix can
allocate another pipe in PID 1's table. -/
theorem noReturnedPipe2_after_overflow {pre tail : List Edge} {s w}
    (inv : Invariant installed (pre ++ tail) s w) (seen : OverflowSeen pre) :
    ∀ e ∈ tail, ∀ c, e.call = some c → c.tid = pid1 → c.nr = 293 → c.result = none := by
  intro e mem c call who nr
  obtain ⟨front, rest, rfl⟩ := List.append_of_mem mem
  let g := pre ++ front
  have split : pre ++ (front ++ e :: rest) = g ++ e :: rest := by simp [g]
  obtain ⟨v, prev⟩ := inv.prefix g.length e (by simp [split])
  have before : Invariant installed g e.before v := by simpa [split] using prev
  obtain ⟨x, xin, over⟩ := seen
  have phase := (before.endpoint.overflow ⟨x, List.mem_append_left _ xin, over⟩).1
  have after : (monAt installed ((g ++ [e]) ++ rest)).valid = true := by
    simpa [g] using inv.endpoint.monitor
  have valid := Contracts.Reply.valid_prefix after
  have obs : (observe installed (monAt installed g) e).valid = true := by
    simpa [monAt, monitor, List.foldl_append] using valid
  cases ret : c.result with
  | none => rfl
  | some val =>
    obtain ⟨keys, j, starts⟩ := pipe2_starting obs call who nr ret
    rw [starts] at phase
    exact phase.elim

end ProvableZdr.Gate.Proof.Sub.MTruncate
