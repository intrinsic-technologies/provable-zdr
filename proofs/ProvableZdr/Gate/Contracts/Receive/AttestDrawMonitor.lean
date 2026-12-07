import ProvableZdr.Gate.Contracts.Receive.AttestDrawAttempts

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser Standards.SECG.ECC

local macro "feedDraw" : term => pure <| Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Observation `ProvableZdr.Spec.Gate.feed)
local macro "unfold_feed" : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Observation `ProvableZdr.Spec.Gate.feed)):ident)

/-- The completed getrandom changes the session and advances the monitor
position. A failed copy feeds the empty draw and contributes no transcript
bytes. The statement also covers retries and non-32-byte results. -/
theorem attest_completed_draw_monitor {h : List Edge} {e : Edge} {c n nonce attempt}
    (call : e.call = some c) (parent : c.tid = pid1) (random : c.nr = 318) (result : c.result = some n)
    (output : e.events.filterMap installed.vsock.output = [])
    (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests)
    (drawing : (monAt installed h).session.phase = .drawing nonce attempt) :
    let a := monAt installed h
    let seen := returnedBytes e c c.args.arg1
    monAt installed (h ++ [e]) = {a with pos := a.pos+1, session := step a.session (.draw (seen.getD .empty))} ∧
      (rxAt installed (h ++ [e])).draws = (rxAt installed h).draws ++ seen.toList := by
  let a := monAt installed h
  let b := (returnedBytes e c c.args.arg1).getD .empty
  have transition := attest_draw_phase drawing b
  have notStarting : ∀ k i, (step a.session (.draw b)).phase ≠ .starting k i := by
    intro k i hp
    change (step a.session (.draw b)).phase = _ at transition
    rw [transition] at hp
    split at hp
    · split at hp
      · cases hp
      · split at hp <;> cases hp
    · cases hp
  have fed : feedDraw a (.draw b) = {a with session := step a.session (.draw b)} := by
    have atPhase : a.session.phase = .drawing nonce attempt := drawing
    unfold_feed
    simp only [atPhase,Id.run,pure]
  have seen : observe installed a e = {a with session := step a.session (.draw b)} := by
    unfold observe
    simp only [call,Option.bind_some,output,nsm_silent log,List.forIn'_nil,List.isEmpty_nil,
      Bool.not_true,Bool.false_eq_true,↓reduceIte,parent,random,result,Id.run,bind,pure,forIn]
    simp
    repeat' first | exact fed | split
  refine ⟨?_,?_⟩
  · unfold monAt monitor
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    change {observe installed a e with pos := a.pos+1} = _
    rw [seen]
    rfl
  · cases got : returnedBytes e c c.args.arg1 <;> simp [rxAt,received,call,parent,random,guard,got]

end ProvableZdr.Gate.Proof.Receive
