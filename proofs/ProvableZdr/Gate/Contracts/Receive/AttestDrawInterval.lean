import ProvableZdr.Gate.Contracts.Receive.AttestDrawAttempts
import ProvableZdr.Gate.Contracts.Receive.AttestDrawOrder

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser Standards.SECG.ECC

private def observedDraw (e : Edge) : Option ByteArray := do
  let c ← e.call
  guard (c.tid == pid1 && c.nr == 318)
  returnedBytes e c c.args.arg1

/-- An interval from the completed challenge to the pending ioctl may
contain arbitrarily many machine instructions and kernel decisions.
Its only observed syscall results are PID 1's completed draws. -/
def AttestDrawEdge (e : Edge) : Prop :=
  e.events.filterMap installed.vsock.output = [] ∧
  e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests ∧
  (e.call = none ∨ ∃ c n b, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 318 ∧
    c.result = some n ∧ returnedBytes e c c.args.arg1 = some b)

local macro "feed" : term => pure <| Lean.mkIdent
  (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Observation `ProvableZdr.Spec.Gate.feed)
local macro "unfoldFeed" : tactic => do
  let n := Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Observation `ProvableZdr.Spec.Gate.feed)
  `(tactic| unfold $n:ident)
local macro "unfoldModify" : tactic => do
  let n := Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Observation `ProvableZdr.Spec.Gate.modifyAttempt)
  `(tactic| unfold $n:ident)

private theorem draw_feed (a : Monitor) (i : Input) : (feed a i).session = step a.session i := by
  unfoldFeed
  simp only [Id.run,bind,pure]
  repeat' first | rfl | split | unfoldModify

private theorem observe_draw_step {e : Edge} (a : Monitor) (edge : AttestDrawEdge e) :
    (observe installed a e).session = (observedDraw e).elim a.session (fun b => step a.session (.draw b)) := by
  obtain ⟨output,log,silent | ⟨c,n,b,call,pid,nr,num,read⟩⟩ := edge
  · simp [observe,observedDraw,silent,output,nsm_silent log,Id.run,bind,pure,forIn]
  · have draw : observedDraw e = some b := by simp [observedDraw,call,pid,nr,read,guard]
    rw [draw]
    change (observe installed a e).session = step a.session (.draw b)
    unfold observe
    simp only [call,Option.bind_some,output,nsm_silent log,List.forIn'_nil,List.isEmpty_nil,
      Bool.not_true,Bool.false_eq_true,↓reduceIte,pid,nr,num,read,Id.run,bind,pure,forIn]
    simp
    split <;> first | exact draw_feed a _ | (split <;> exact draw_feed a _)

/-- Fold the actual syscall observations over the interval. The same physical
edges determine the reference session and the entropy list in the transcript. -/
theorem attest_draw_interval {h tail : List Edge} (evs : ∀ e ∈ tail, AttestDrawEdge e) :
    (monAt installed (h ++ tail)).session =
      (rxAt installed tail).draws.foldl (fun st b => step st (.draw b)) (monAt installed h).session := by
  change _ = (tail.filterMap observedDraw).foldl _ _
  induction tail generalizing h with
  | nil => simp
  | cons e es ih =>
    have atOne : (monAt installed (h ++ [e])).session =
        (observedDraw e).elim (monAt installed h).session (fun b => step (monAt installed h).session (.draw b)) := by
      simpa only [monAt,monitor,history,List.foldl_append,List.foldl_cons,List.foldl_nil] using
        observe_draw_step (monAt installed h) (evs e List.mem_cons_self)
    rw [show h ++ e :: es = (h ++ [e]) ++ es by simp,
      ih (fun f mem => evs f (List.mem_cons_of_mem _ mem)),atOne]
    cases seen : observedDraw e <;> simp [seen]

/-- The monitor expects the same CBOR request that the driver reads: its
challenge is the completed input and its public key comes from the draw. -/
theorem attest_expected_request {pre later : List Edge} {nonce attempt key}
    (beginPhase : (monAt installed pre).session.phase = .drawing nonce attempt) (room : attempt < 8)
    (edges : ∀ e ∈ later, AttestDrawEdge e)
    (endPhase : (monAt installed (pre ++ later)).session.phase = .nsm key) :
    ∃ pk, Hpke.publicKey key = some pk ∧
      (monAt installed (pre ++ later)).session.actions.back? = some (.attest (attestation nonce pk)) := by
  rw [attest_draw_interval edges] at endPhase ⊢
  exact attest_action_of_draws _ beginPhase room endPhase

end ProvableZdr.Gate.Proof.Receive
