import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.AttestTail
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc
import ProvableZdr.Gate.Proof.Machine.Pid1NotExec
import ProvableZdr.Gate.Proof.ReceiveRunSilent
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # Call-free intervals in the ATTEST loop

A kept-since row can exclude every saved syscall PC from an interval. If the
interval starts with no child, PID 1 is the only possible actor throughout it.
Neither a syscall completion nor a new child can occur in that interval. -/

namespace ProvableZdr.Gate.Proof.Pid1Crypto
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup Sub.Kept

private theorem quiet_edge_no_saved {h x w} (inv : Invariant installed h x.before w)
    (step : Engine.step P x.before x.decision = .next x.after x.events)
    (child : outstandingChild h = none)
    (free : ∀ t en, x.before.external.task? pid1 = some t → ¬ Coverage.Carries t.phase en) :
    x.call = none ∧ Receive.AttestDrawEdge x := by
  have only := only_pid1 inv child
  have actorPid {t} (who : x.actor = some t) : t = pid1 := by
    obtain ⟨task, f⟩ := edge_actor_present who step
    exact only _ _ f
  have mi := inv.sourceFacts.machine
  rcases x with ⟨s, d, u, es⟩
  have finish (nc : (Edge.mk s d u es).call = none) (silent : CensusSilent s u es) :
      (Edge.mk s d u es).call = none ∧ Receive.AttestDrawEdge ⟨s,d,u,es⟩ :=
    ⟨nc, by simp [silent.1], silent.2, .inl nc⟩
  change Engine.step P s d = .next u es at step
  cases d with
  | run i =>
    cases cur : s.external.current with
    | none => simp [Engine.step, cur] at step
    | some tid =>
      have tidEq := actorPid (t := tid) (by simpa [Edge.actor] using cur)
      exact finish rfl (Receive.pid1_run_silent mi (tidEq ▸ cur) step)
  | schedule tid =>
    obtain rfl := actorPid (t := tid) rfl
    exact finish rfl (Receive.pid1_schedule_silent mi step)
  | trigger file answers => exact (trigger_impossible mi step).elim
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => exact finish rfl (reap_silent step)
  | network id ev => exact ⟨rfl, network_draw_edge mi step⟩
  | reply a =>
    obtain ⟨_, facts⟩ := mi.procs
    have noNotice : s.external.notifyingChild = none := facts.noNotification
    cases cur : s.external.current with
    | none => simp [Engine.step, cur, noNotice] at step
    | some tid =>
      obtain rfl := actorPid (t := tid) (by simpa [Edge.actor] using cur)
      cases hp : s.external.pendingSyscall? pid1 with
      | none =>
        exact finish (by simp [Edge.call, cur, hp])
          ((Receive.noCallSilent_of_not_exec pid1NotExec).stage inv mi cur hp step)
      | some p =>
        obtain ⟨found, phase, _⟩ := Contracts.Attempt.ref_task p
        exact (free _ _ found (.inl phase)).elim
  | resume tid a =>
    obtain rfl := actorPid (t := tid) rfl
    have clear : ∀ task, s.external.task? pid1 = some task → ∀ en wait, task.phase ≠ .blocked en wait :=
      fun task f en wait ph => free task en f (.inr (.inl ⟨wait, ph⟩))
    rw [VM.engine_resume_notBlocked pid1 a clear] at step
    contradiction

/-- Every edge in a saved-syscall-free suffix is a draw edge, and its list of
completed draws is empty. -/
theorem quiet_suffix_no_saved {pre rest : List Edge} {s w}
    (inv : Invariant installed (pre ++ rest) s w) (child : outstandingChild pre = none)
    (free : ∀ x ∈ rest, ∀ t en, x.before.external.task? pid1 = some t → ¬ Coverage.Carries t.phase en) :
    (∀ x ∈ rest, Receive.AttestDrawEdge x) ∧ (rxAt installed rest).draws = [] := by
  induction rest generalizing pre with
  | nil => exact ⟨by simp, rfl⟩
  | cons x rest ih =>
    obtain ⟨v, src⟩ := inv_split inv rfl
    have step := (last_segment (e := x) inv.reached).1
    obtain ⟨call, draw⟩ := quiet_edge_no_saved src step child (free x List.mem_cons_self)
    have child' := (Receive.outstanding_snoc_noCall pre x call).trans child
    have inv' : Invariant installed ((pre ++ [x]) ++ rest) s w := by simpa using inv
    obtain ⟨edges, draws⟩ := ih inv' child' (fun y mem => free y (List.mem_cons_of_mem _ mem))
    refine ⟨fun y mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ draw) (edges y), ?_⟩
    rw [show x :: rest = [x] ++ rest from rfl, draws_append, draws]
    simp [rxAt, received, call]

/-- A register or memory row that omits every SYSCALL excludes saved PID-1
entries throughout its suffix, even while a crypto call is in progress. -/
theorem quiet_since_anchor {r : Row} {h s w h0 e0 rest}
    (inv : Invariant installed h s w) (split : h = h0 ++ e0 :: rest)
    (child : outstandingChild (h0 ++ [e0]) = none)
    (noSys : (r.live ++ r.anchors).all PhaseSrc.noSys = true)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx, Here x.before ctx →
      ReleasePC.reached ctx.RIP.toNat = true → ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx p) :
    (∀ x ∈ rest, Receive.AttestDrawEdge x) ∧ (rxAt installed rest).draws = [] := by
  apply quiet_suffix_no_saved (pre := h0 ++ [e0]) (by simpa [split] using inv) child
  intro x mem task entry f carries
  obtain ⟨g, post, hg⟩ := List.append_of_mem mem
  have cut : h = (h0 ++ e0 :: g) ++ x :: post := by simp [split, hg]
  obtain ⟨_, src⟩ := inv_split inv cut
  have mi := src.sourceFacts.machine
  have measured : ∀ row ∈ Coverage.syscallRows, ReleasePC.reached row.1 = true := by decide +kernel
  have reach := measured _ (PhaseSrc.saved_row mi f carries)
  obtain ⟨p, pm, onP⟩ := stay g x post hg _ (.inr ⟨task, entry, f, carries, rfl⟩) reach
  exact PhaseSrc.sys_off (List.all_eq_true.mp noSys p pm) mi f carries onP

/-- Include the anchor's run step in the silent interval. -/
theorem quiet_from_anchor {r : Row} {h s w h0 e0 rest v i}
    (inv : Invariant installed h s w) (split : h = h0 ++ e0 :: rest)
    (src : Invariant installed h0 e0.before v) (sel : Control.selected e0.before)
    (dec : e0.decision = .run i) (noChild : outstandingChild h0 = none)
    (noSys : (r.live ++ r.anchors).all PhaseSrc.noSys = true)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx, Here x.before ctx →
      ReleasePC.reached ctx.RIP.toNat = true → ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx p) :
    (∀ x ∈ e0 :: rest, Receive.AttestDrawEdge x) ∧ (rxAt installed (e0 :: rest)).draws = [] := by
  have step := (last_segment (e := e0) (split ▸ inv.reached)).1
  have call : e0.call = none := by cases e0; simp_all [Edge.call]
  have silent := Receive.pid1_run_silent src.sourceFacts.machine sel.1 (dec ▸ step)
  have draw : Receive.AttestDrawEdge e0 := ⟨by simp [silent.1], silent.2, .inl call⟩
  have child := (Receive.outstanding_snoc_noCall h0 e0 call).trans noChild
  obtain ⟨edges, empty⟩ := quiet_since_anchor inv split child noSys stay
  refine ⟨fun x mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ draw) (edges x), ?_⟩
  rw [show e0 :: rest = [e0] ++ rest from rfl, draws_append, empty]
  simp [rxAt, received, call]

end ProvableZdr.Gate.Proof.Pid1Crypto
