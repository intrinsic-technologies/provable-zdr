import ProvableZdr.Gate.Proof.AttestIoctlEmission
import ProvableZdr.Gate.Contracts.Attempt.Monitor

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude Contracts.Wire Contracts.Attempt

private theorem nsm_step_draw {s : Session} {key : ByteArray}
    (phase : s.phase = .nsm key) (bytes : ByteArray) : step s (.draw bytes) = s := by
  cases s with
  | mk lifetime ph pending actions =>
    cases phase
    rfl

private theorem nsm_feed_draw {a : Monitor} {key : ByteArray}
    (phase : a.session.phase = .nsm key) (bytes : ByteArray) :
    (privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed) a (.draw bytes) = a := by
  rw [feed_def, nsm_step_draw phase]
  simp [phase, Id.run, pure]

/-- For an ATTEST-site getrandom, either source phase stated by `AttestReturnPhase`
suffices. The session processes the draw in `.drawing` and ignores it in `.nsm`. -/
theorem attest_getrandom_return_valid {M h s w d u es c}
    (census : AttestSiteSteps M) (phase : AttestReturnPhase M)
    (edge : AttestReturnEdge M h s w d u es c) (random : c.nr = 318) :
    (monAt installed (h ++ [⟨s, d, u, es⟩])).valid = true := by
  let e : Edge := ⟨s, d, u, es⟩
  have parent : c.tid = pid1 := attest_actor edge.site _ (call_actor edge.call)
  have output : e.events.filterMap installed.vsock.output = [] := by simp [e, edge.empty]
  have log : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
    apply Classical.byContradiction
    intro changed
    obtain ⟨other, called, ioctl⟩ :=
      (census edge.inv edge.machine edge.network edge.turn edge.site edge.step).2.2 changed
    cases Option.some.inj (called.symm.trans edge.call)
    omega
  have silent : installed.nsm.observe e = ([], []) := nsm_silent log
  have call : e.call = some c := edge.call
  have valid := edge.inv.endpoint.monitor
  cases result : c.result with
  | none =>
    have same : observe installed (monAt installed h) e = monAt installed h := by
      simp [observe, call, output, silent, parent, random, result, Id.run, bind, pure, forIn]
    rw [monAt_snoc, same]
    exact valid
  | some n =>
    rcases phase edge with ⟨key, nsm⟩ | ⟨nonce, attempt, drawing⟩
    · have same : observe installed (monAt installed h) e = monAt installed h := by
        unfold observe
        simp only [call, Option.bind_some, output, silent, List.forIn'_nil, List.isEmpty_nil,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, parent, random, result, Id.run, bind, pure, forIn]
        simp
        repeat' first | exact nsm_feed_draw nsm _ | split
      rw [monAt_snoc, same]
      exact valid
    · rw [(Receive.attest_completed_draw_monitor call parent random result output log drawing).1]
      exact valid

/-- The request history and log growth identify the one request observed on this edge. -/
theorem attest_ioctl_observed_request {M h s w d u es c}
    (ioctls : AttestIoctlNsmOk M) (edge : AttestReturnEdge M h s w d u es c) (ioctl : c.nr = 16) :
    let e : Edge := ⟨s, d, u, es⟩
    let rx := rxAt installed (h ++ [e])
    ∃ nonce key pk, challenge rx = some nonce ∧ sk rx = some key ∧ Hpke.publicKey key = some pk ∧
      (installed.nsm.observe e).1 = [attestation nonce pk] := by
  let e : Edge := ⟨s, d, u, es⟩
  have grow := attest_ioctl_emission_grows_log edge ioctl
  have nonempty : (installed.nsm.observe e).1 ≠ [] := by
    intro empty
    have count : u.external.drivers.nsmRequests.size - s.external.drivers.nsmRequests.size = 0 := by
      simpa [installed, installedModel, nsmAPI, e] using congrArg List.length empty
    omega
  have requests := ioctls edge ioctl
  unfold NSMRequestsOk at requests
  have append : nsmRequests installed (history (h ++ [e])) =
      nsmRequests installed (history h) ++ (installed.nsm.observe e).1 := by simp [nsmRequests]
  rcases requests with empty | ⟨nonce, key, pk, foundNonce, foundKey, foundPublicKey, all⟩
  · exact (nonempty (List.append_eq_nil_iff.mp (append.symm.trans empty)).2).elim
  · have all : nsmRequests installed (history h) ++ (installed.nsm.observe e).1 =
        [attestation nonce pk] := append.symm.trans all
    cases prior : nsmRequests installed (history h) with
    | nil => exact ⟨nonce, key, pk, foundNonce, foundKey, foundPublicKey, by simpa [prior] using all⟩
    | cons first rest =>
      rw [prior] at all
      have tail := (List.cons.inj all).2
      exact (nonempty (List.append_eq_nil_iff.mp tail).2).elim

/-- Given agreement between the transcript and the monitor on the ioctl, the
three ATTEST premises suffice for validity. -/
theorem attest_return_valid_of_request_alignment {M : KernelState → Prop}
    (census : AttestSiteSteps M) (phase : AttestReturnPhase M) (ioctls : AttestIoctlNsmOk M)
    (aligned : ∀ {h s w d u es c nonce key pk},
      AttestReturnEdge M h s w d u es c → c.nr = 16 →
      let rx := rxAt installed (h ++ [⟨s, d, u, es⟩])
      challenge rx = some nonce → sk rx = some key → Hpke.publicKey key = some pk →
      (∃ k, (monAt installed h).session.phase = .nsm k) ∧
      (monAt installed h).session.actions.back? = some (.attest (attestation nonce pk))) :
    AttestReturnValid M := by
  intro h s w d u es c edge
  rcases edge.number with ioctl | random
  · let e : Edge := ⟨s, d, u, es⟩
    obtain ⟨nonce, key, pk, foundNonce, foundKey, foundPublicKey, observed⟩ :=
      attest_ioctl_observed_request ioctls edge ioctl
    obtain ⟨⟨k, nsm⟩, expected⟩ := aligned edge ioctl foundNonce foundKey foundPublicKey
    have parent : c.tid = pid1 := attest_actor edge.site _ (call_actor edge.call)
    have output : e.events.filterMap installed.vsock.output = [] := by simp [e, edge.empty]
    rw [monAt_snoc]
    change (observe installed (monAt installed h) e).valid = true
    rw [attest_submission_valid edge.call parent ioctl output observed (nsm_replies_le_one e) nsm expected]
    exact edge.inv.endpoint.monitor
  · exact attest_getrandom_return_valid census phase edge random

end ProvableZdr.Gate.Proof
