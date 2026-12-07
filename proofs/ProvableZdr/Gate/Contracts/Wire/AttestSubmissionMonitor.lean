import ProvableZdr.Gate.Proof.Engine

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

local macro "unfoldFileStep" : tactic => do
  let n := Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Observation `ProvableZdr.Spec.Gate.fileStep)
  `(tactic| unfold $n:ident)
local macro "unfoldRequestStep" : tactic => do
  let n := Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Observation `ProvableZdr.Spec.Gate.requestStep)
  `(tactic| unfold $n:ident)

/-- The monitor accepts the expected submission even on a driver error. It
retains its NSM phase when the observed ioctl carries no response. -/
theorem attest_submission_without_response {m : Model} {a : Monitor} {e : Edge} {c key request}
    (call : e.call = some c) (parent : c.tid = pid1) (ioctl : c.nr = 16)
    (output : e.events.filterMap m.vsock.output = []) (seen : m.nsm.observe e = ([request],[]))
    (phase : a.session.phase = .nsm key) (expected : a.session.actions.back? = some (.attest request)) :
    observe m a e = a := by
  cases result : c.result with
  | none => simp [observe,output,seen,phase,expected,call,parent,ioctl,result,Id.run,bind,pure,forIn]
  | some n =>
    cases active : a.active with
    | none =>
      simp [observe,output,seen,phase,expected,call,parent,ioctl,result,active,Id.run,bind,pure,forIn]
      unfoldFileStep
      simp [phase]
      rw [←active]
    | some idx =>
      cases attempt : a.attempts[idx]? with
      | none =>
        simp [observe,output,seen,phase,expected,call,parent,ioctl,result,active,attempt,Id.run,bind,pure,forIn]
        unfoldFileStep
        simp [phase]
        rw [←active]
      | some q =>
        simp [observe,output,seen,phase,expected,call,parent,ioctl,result,active,attempt,Id.run,bind,pure,forIn]
        unfoldRequestStep
        simp [ioctl]
        rw [←active]

end ProvableZdr.Gate.Contracts.Wire
