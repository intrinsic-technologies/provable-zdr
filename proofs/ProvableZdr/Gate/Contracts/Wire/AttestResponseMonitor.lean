import ProvableZdr.Gate.Contracts.Wire.AttestSubmissionMonitor

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

/-- `simpSession f` / `simpObs f` unfold the private definition `f` of the
reference session / monitor by its equation lemmas. -/
local syntax "simpSession" ident : tactic
macro_rules
  | `(tactic| simpSession $n:ident) =>
    `(tactic| simp only [$(Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Session (`ProvableZdr.Spec.Gate ++ n.getId))):ident])
local syntax "simpObs" ident : tactic
macro_rules
  | `(tactic| simpObs $n:ident) =>
    `(tactic| simp only [$(Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Observation (`ProvableZdr.Spec.Gate ++ n.getId))):ident])

local macro "advanceT" : term => pure <| Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Session `ProvableZdr.Spec.Gate.advance)
local macro "pauseT" : term => pure <| Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Session `ProvableZdr.Spec.Gate.pause)
local macro "sendFrameT" : term => pure <| Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Session `ProvableZdr.Spec.Gate.sendFrame)

/-- An observed document selects its DOC frame and continuation. An invalid
device response starts truncation. -/
theorem attest_response_phase {s : Session} {key} (phase : s.phase = .nsm key) (raw : ByteArray) :
    (step s (.nsm raw)).phase = match document raw with
      | some doc => .sending ⟨0x81,doc⟩ (.load key)
      | none => .truncating := by
  cases s with
  | mk lifetime ph pending actions =>
    cases phase
    have adv : advanceT ⟨lifetime,.nsm key,pending,actions⟩ (.nsm raw) =
        match document raw with
        | some doc => sendFrameT ⟨lifetime,.nsm key,pending,actions⟩ ⟨0x81,doc⟩ (.load key)
        | none => pauseT ⟨lifetime,.nsm key,pending,actions⟩ := rfl
    unfold step
    rw [adv]
    cases document raw <;> rfl

local macro "feedT" : term => pure <| Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Observation `ProvableZdr.Spec.Gate.feed)
local macro "unfoldFeed" : tactic => do
  let n := Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Observation `ProvableZdr.Spec.Gate.feed)
  `(tactic| unfold $n:ident)
local macro "unfoldFileStep" : tactic => do
  let n := Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Observation `ProvableZdr.Spec.Gate.fileStep)
  `(tactic| unfold $n:ident)
local macro "unfoldRequestStep" : tactic => do
  let n := Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Observation `ProvableZdr.Spec.Gate.requestStep)
  `(tactic| unfold $n:ident)

/-- With the expected request, an observed response changes just the
reference session. This also records the effect of a malformed document. -/
theorem attest_submission_with_response {m : Model} {a : Monitor} {e : Edge} {c key request raw}
    (call : e.call = some c) (parent : c.tid = pid1) (ioctl : c.nr = 16)
    (output : e.events.filterMap m.vsock.output = []) (seen : m.nsm.observe e = ([request],[raw]))
    (phase : a.session.phase = .nsm key) (expected : a.session.actions.back? = some (.attest request)) :
    observe m a e = {a with session := step a.session (.nsm raw)} := by
  have next := attest_response_phase phase raw
  cases decoded : document raw <;> simp only [decoded] at next
  all_goals
    have fed : ∀ b : Monitor, b.session = a.session →
        feedT b (.nsm raw) = {b with session := step a.session (.nsm raw)} := by
      intro b same
      unfoldFeed
      simp [same,phase,next,Id.run]
      try rfl
    cases result : c.result with
    | none => simp [observe,output,seen,expected,phase,call,parent,ioctl,result,Id.run,bind,pure,forIn,fed]
    | some n =>
      cases active : a.active with
      | none =>
        simp [observe,output,seen,phase,expected,call,parent,ioctl,result,active,Id.run,bind,pure,forIn,fed]
        unfoldFileStep
        simp [next]
      | some idx =>
        cases attempt : a.attempts[idx]? with
        | none =>
          simp [observe,output,seen,phase,expected,call,parent,ioctl,result,active,attempt,Id.run,bind,pure,forIn,fed]
          unfoldFileStep
          simp [next]
        | some q =>
          simp [observe,output,seen,phase,expected,call,parent,ioctl,result,active,attempt,Id.run,bind,pure,forIn,fed]
          unfoldRequestStep
          simp [ioctl,next]

/-- The monitor stays valid across the expected submission, with or
without a copied response. -/
theorem attest_submission_valid {m : Model} {a : Monitor} {e : Edge} {c key request}
    (call : e.call = some c) (parent : c.tid = pid1) (ioctl : c.nr = 16)
    (output : e.events.filterMap m.vsock.output = []) (requests : (m.nsm.observe e).1 = [request])
    (replies : (m.nsm.observe e).2.length ≤ 1)
    (phase : a.session.phase = .nsm key) (expected : a.session.actions.back? = some (.attest request)) :
    (observe m a e).valid = a.valid := by
  cases seen : m.nsm.observe e with
  | mk reqs raws =>
    rw [seen] at requests replies
    simp only at requests replies
    subst requests
    match raws, replies with
    | [], _ => rw [attest_submission_without_response call parent ioctl output seen phase expected]
    | [raw], _ => rw [attest_submission_with_response call parent ioctl output seen phase expected]

end ProvableZdr.Gate.Contracts.Wire
