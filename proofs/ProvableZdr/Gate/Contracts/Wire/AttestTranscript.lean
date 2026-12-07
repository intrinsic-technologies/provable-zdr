import Lean
import ProvableZdr.Gate.Contracts.Wire.AttestPayloadSize
import ProvableZdr.Gate.Contracts.Wire.AttestEncoderSpan
import ProvableZdr.Gate.Contracts.CallSetup.LocalEffects.Part00

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser Standards.SECG.ECC

/-- An ioctl generates neither a socket read nor a getrandom draw, including
when the NSM answer changes the response component of the transcript. -/
theorem ioctl_transcript_inputs {h : List Edge} {e : Edge} {c : Call}
    (call : e.call = some c) (nr : c.nr = 16) :
    (rxAt installed (h ++ [e])).frames = (rxAt installed h).frames ∧
    (rxAt installed (h ++ [e])).draws = (rxAt installed h).draws := by
  simp [rxAt,received,call,nr,guard]

local macro "nextFrame" : term => pure <| Lean.mkIdent
  (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Statements `ProvableZdr.Spec.Gate.nextFrame)
local macro "unfoldFrame" : tactic => do
  let n := Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Statements `ProvableZdr.Spec.Gate.nextFrame)
  `(tactic| unfold $n:ident)

/-- Before scalar generation there can be no archived submission. A suffix
whose edges retain the device log therefore ends at the first submission. -/
theorem first_submission_of_quiet_suffix {pre later : List Edge} {s w}
    (inv : Invariant installed pre s w) (noKey : sk (rxAt installed pre) = none)
    (quiet : ∀ e ∈ later, e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) :
    nsmRequests installed (history (pre ++ later)) = [] := by
  have empty : nsmRequests installed (history pre) = [] := by
    rcases inv.endpoint.nsm with empty | ⟨_,_,_,_,selected,_⟩
    · exact empty
    · rw [noKey] at selected; contradiction
  have silent : ∀ e ∈ later, (installed.nsm.observe e).1 = [] :=
    fun e mem => by simp [installed,nsmAPI,quiet e mem]
  have suffix : later.flatMap (fun e => (installed.nsm.observe e).1) = [] := by
    clear quiet
    induction later with
    | nil => rfl
    | cons e es ih =>
      rw [List.flatMap_cons,silent e List.mem_cons_self,List.nil_append]
      exact ih (fun z mem => silent z (List.mem_cons_of_mem _ mem))
  simpa only [history,nsmRequests,List.flatMap_append,suffix,List.append_nil] using empty

end ProvableZdr.Gate.Contracts.Wire
