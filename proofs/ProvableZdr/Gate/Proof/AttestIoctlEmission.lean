import ProvableZdr.Gate.Proof.AttestMonitorPremises
import ProvableZdr.Gate.Contracts.Attempt.Private

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude

expose_eqn ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep as attest_file_step_eq
expose_eqn ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep as attest_request_step_eq

private theorem ioctl_observe {m : Model} {a : Monitor} {e : Edge} {c : Call}
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 16)
    (out : e.events.filterMap m.vsock.output = []) (silent : m.nsm.observe e = ([],[])) :
    observe m a e = a := by
  have file (n : Int) : (privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep) a e c n = a := by
    rw [attest_file_step_eq]
    cases a.session.phase <;> simp [nr,Id.run,pure] <;> repeat' split <;> rfl
  have req (q : Attempt) (n : Int) :
      (privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep) a q e c n = a := by
    rw [attest_request_step_eq]
    simp [nr]
  cases res : c.result <;> simp [observe,call,pid,nr,out,silent,res,Id.run,bind,pure,forIn]
  all_goals repeat' first | rw [file] | rw [req] | rfl | split

/-- A PID-1 ioctl with no submitted request leaves every component of the
observation unchanged, including socket history and the active attempt. -/
theorem attest_ioctl_without_submission {h s d u c}
    (call : (Edge.mk s d u []).call = some c) (pid : c.tid = pid1) (nr : c.nr = 16)
    (empty : (installed.nsm.observe ⟨s,d,u,[]⟩).1 = []) : NoEmission h s d u [] := by
  let e := Edge.mk s d u []
  have actor : e.actor = some pid1 := (Contracts.Reply.call_actor call).trans (congrArg some pid)
  have reqs : (u.external.drivers.nsmRequests.extract s.external.drivers.nsmRequests.size u.external.drivers.nsmRequests.size).toList.map octets = [] := empty
  have silent : installed.nsm.observe e = ([],[]) := by
    change (_, _) = ([],[])
    apply Prod.ext reqs
    dsimp only [installed,nsmAPI,e]
    rw [reqs]
    rfl
  have seen : e.call = some c := call
  have noEvents : e.events = [] := rfl
  refine ⟨rfl,silent,?_,?_,?_⟩
  · change rxAt installed (h ++ [e]) = rxAt installed h
    simp [rxAt,received,List.filterMap_append,seen,silent,actor,noEvents,pid,nr,
      bind,Option.bind,guard,failure,Alternative.failure]
  · change socketHistory installed (history (h ++ [e])) = socketHistory installed (history h)
    unfold socketHistory
    rw [List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil,seen]
    simp [nr,pid,noEvents,Id.run,bind,pure]
  · rw [monAt_snoc,ioctl_observe call pid nr rfl silent]

/-- An emitting ATTEST ioctl necessarily grew the kernel's request log.
This excludes all Linux and NSM returns preceding device submission. -/
theorem attest_ioctl_emission_grows_log {M h s w d u es c}
    (edge : AttestReturnEdge M h s w d u es c) (nr : c.nr = 16) :
    s.external.drivers.nsmRequests.size < u.external.drivers.nsmRequests.size := by
  apply Classical.byContradiction
  intro bounded
  have eq : es = [] := edge.empty
  subst es
  have outside : u.external.drivers.nsmRequests.size ≤ s.external.drivers.nsmRequests.size := by omega
  have empty : (installed.nsm.observe ⟨s,d,u,[]⟩).1 = [] := by
    change (u.external.drivers.nsmRequests.extract _ _).toList.map octets = []
    simp [Nat.sub_eq_zero_of_le outside]
  have emits := edge.emitting
  unfold Emitting at emits
  rw [edge.step] at emits
  exact emits (attest_ioctl_without_submission edge.call (attest_actor edge.site _ (call_actor edge.call)) nr empty)

end ProvableZdr.Gate.Proof
