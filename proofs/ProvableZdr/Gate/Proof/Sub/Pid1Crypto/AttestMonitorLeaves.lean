import ProvableZdr.Gate.Proof.AttestReturnPremises
import ProvableZdr.Gate.Proof.AttestIoctlEmission
import ProvableZdr.Gate.Proof.AttestReturnFrame
import ProvableZdr.Gate.Contracts.Wire.AttestLiveReturn
import ProvableZdr.Gate.Proof.AttestBufferCuts
import ProvableZdr.Gate.Census.Prov.DrawSteps
import ProvableZdr.Gate.Contracts.Receive.AttestDrawCall
import ProvableZdr.Gate.Contracts.Reply.ReceivedPrefix
import ProvableZdr.Gate.Contracts.Wire.AttestTranscript

/-! # ATTEST monitor validity and refinement from the retry history

`ZdrInstance.attestValid` and `ZdrInstance.attestRefined` both need, at an NSM
ioctl completion, the request the monitor expects (`AttestIoctlExpected`).
It follows from three existing leaves (`attestRetryHistory`, `attestIoctlNsm`,
`attestCensus`) and one fact about the start of the retry interval,
`AttestDrawingOrigin`:
* `(rxAt pre).draws = []`: no PID-1 getrandom completes before the monitor
  starts drawing (`attestNoDrawBeforeDrawing`);
* `challenge (rxAt pre) = some nonce`: the monitor's nonce is the transcript
  challenge (the input/monitor synchronisation that the Receive lemmas take as
  their `bytes` premise).

A getrandom completion needs no drawing-phase premise: in the `.nsm` phase a
draw leaves the monitor unchanged, so validity and the refinement's monitor
facts hold in both phases that `attestPhase` allows. -/

namespace ProvableZdr.Gate.Proof.Pid1Crypto
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls Contracts.Wire Standards.SECG.ECC
open CallSetup X86 X86Proofs X86.UserProcess

/-- The exact statement of `ZdrInstance.attestRetryHistory`. -/
def AttestRetryHistory (M : KernelState → Prop) : Prop :=
  ∀ {h s w d u es c}, AttestReturnEdge M h s w d u es c →
    ∃ (pre later : List Edge) (nonce : ByteArray) (bad : List ByteArray), h = pre ++ later ∧
      (monAt installed pre).session.phase = .drawing nonce 0 ∧
      (∀ e ∈ later, Receive.AttestDrawEdge e) ∧ bad.length < 8 ∧
      (∀ b ∈ bad, b.size = 32 ∧ Keys.decodeSecret Hpke.domain b = none) ∧
      ((rxAt installed later).draws = bad ∨
        ∃ key scalar, (rxAt installed later).draws = bad ++ [key] ∧ key.size = 32 ∧
          Keys.decodeSecret Hpke.domain key = some scalar)

/-- Named premise, not proved here. At a reached prefix where the monitor has
just started drawing: (1) PID 1 has completed no getrandom
(`attestNoDrawBeforeDrawing`: the only getrandom site is the
CALL at 0x401453, reached after the ATTEST marker); (2) the transcript's
challenge is the monitor's nonce (monitor/input synchronisation along the
history, taken as the `bytes` premise by the Receive read lemmas). -/
def AttestDrawingOrigin : Prop :=
  ∀ {pre : List Edge} {s : KernelState} {w : Cursor} {nonce : ByteArray},
    Invariant installed pre s w → (monAt installed pre).session.phase = .drawing nonce 0 →
    (rxAt installed pre).draws = [] ∧ challenge (rxAt installed pre) = some nonce

/-- The retry history together with the transcript facts at its drawing start
(no earlier draw, and the transcript challenge is the monitor's nonce). It
implies `AttestRetryHistory` and replaces `AttestDrawingOrigin` below. -/
def AttestRetryOrigin (M : KernelState → Prop) : Prop :=
  ∀ {h s w d u es c}, AttestReturnEdge M h s w d u es c →
    ∃ (pre later : List Edge) (nonce : ByteArray) (bad : List ByteArray), h = pre ++ later ∧
      (monAt installed pre).session.phase = .drawing nonce 0 ∧
      (rxAt installed pre).draws = [] ∧ challenge (rxAt installed pre) = some nonce ∧
      (∀ e ∈ later, Receive.AttestDrawEdge e) ∧ bad.length < 8 ∧
      (∀ b ∈ bad, b.size = 32 ∧ Keys.decodeSecret Hpke.domain b = none) ∧
      ((rxAt installed later).draws = bad ∨
        ∃ key scalar, (rxAt installed later).draws = bad ++ [key] ∧ key.size = 32 ∧
          Keys.decodeSecret Hpke.domain key = some scalar)

theorem AttestRetryOrigin.history {M : KernelState → Prop} (retry : AttestRetryOrigin M) :
    AttestRetryHistory M := by
  intro h s w d u es c edge
  obtain ⟨pre, later, nonce, bad, split, started, _, _, edges, bound, invalid, order⟩ := retry edge
  exact ⟨pre, later, nonce, bad, split, started, edges, bound, invalid, order⟩

/-! ## Transcript facts -/

local macro "nextFrame" : term => pure <| Lean.mkIdent
  (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Statements `ProvableZdr.Spec.Gate.nextFrame)
local macro "unfoldFrame" : tactic => do
  let n := Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Statements `ProvableZdr.Spec.Gate.nextFrame)
  `(tactic| unfold $n:ident)
local macro "unfoldFeed" : tactic => do
  let n := Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Observation `ProvableZdr.Spec.Gate.feed)
  `(tactic| unfold $n:ident)

private theorem nextFrame_append {phase : Phase} {kind : UInt8} (xs ys : List Frame) {f : Frame}
    {rest : List Frame} (found : nextFrame phase kind xs = some (f, rest)) :
    nextFrame phase kind (xs ++ ys) = some (f, rest ++ ys) := by
  induction xs with
  | nil => revert found; unfoldFrame; intro found; cases found
  | cons x xs ih =>
    rw [List.cons_append]
    revert found
    unfoldFrame
    intro found
    split at found
    · cases found
    · rename_i ok
      rw [if_neg ok]
      split at found
      · rename_i k
        rw [if_pos k]
        cases found
        rfl
      · rename_i k
        rw [if_neg k]
        exact ih found

theorem challenge_of_frames_prefix {a b : Received} {n : ByteArray} (pre : a.frames <+: b.frames)
    (found : challenge a = some n) : challenge b = some n := by
  obtain ⟨ys, eq⟩ := pre
  unfold challenge at found ⊢
  rw [← eq]
  cases hx : nextFrame .attest 1 a.frames with
  | none => simp [hx] at found
  | some p =>
    obtain ⟨f, rest⟩ := p
    rw [nextFrame_append _ ys hx]
    simpa [hx] using found

theorem frames_prefix (pre later : List Edge) :
    (rxAt installed pre).frames <+: (rxAt installed (pre ++ later)).frames :=
  (Contracts.Reply.received_prefix installed pre later).1

theorem draws_append (a b : List Edge) :
    (rxAt installed (a ++ b)).draws = (rxAt installed a).draws ++ (rxAt installed b).draws := by
  simp [rxAt, received, List.filterMap_append]

theorem sk_of_rejected {rx : Received} {bad : List ByteArray} (draws : rx.draws = bad)
    (invalid : ∀ b ∈ bad, b.size = 32 ∧ Keys.decodeSecret Hpke.domain b = none) : sk rx = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro b mem
  have member := List.mem_of_mem_take ((List.takeWhile_sublist _).subset mem)
  rw [draws] at member
  simp [(invalid b member).2]

theorem sk_of_retry {rx : Received} {bad : List ByteArray} {key scalar} (draws : rx.draws = bad ++ [key])
    (bound : bad.length < 8) (invalid : ∀ b ∈ bad, b.size = 32 ∧ Keys.decodeSecret Hpke.domain b = none)
    (size : key.size = 32) (decoded : Keys.decodeSecret Hpke.domain key = some scalar) : sk rx = some key := by
  unfold sk
  rw [draws, List.take_of_length_le (by simp; omega),
    List.takeWhile_append_of_pos (fun b mem => beq_iff_eq.mpr (invalid b mem).1)]
  simp only [List.takeWhile_cons, size, beq_self_eq_true, ite_true, List.takeWhile_nil, List.findSome?_append]
  have reject : bad.findSome? (fun b => do
      let _ ← Keys.decodeSecret Hpke.domain b
      return b) = none := List.findSome?_eq_none_iff.mpr (fun b mem => by simp [(invalid b mem).2])
  rw [reject]
  simp [decoded]

/-! ## Monitor phases along the retry interval -/

theorem rejected_phase {t : Session} {nonce : ByteArray} {n : Nat} (bad : List ByteArray)
    (start : t.phase = .drawing nonce n) (room : n + bad.length < 8)
    (invalid : ∀ b ∈ bad, b.size = 32 ∧ Keys.decodeSecret Hpke.domain b = none) :
    (bad.foldl (fun st b => step st (.draw b)) t).phase = .drawing nonce (n + bad.length) := by
  induction bad generalizing t n with
  | nil => simpa using start
  | cons b bs ih =>
    obtain ⟨size, rejected⟩ := invalid b List.mem_cons_self
    have one : (step t (.draw b)).phase = .drawing nonce (n+1) := by
      rw [Receive.attest_draw_phase start b]
      simp only [size, rejected, ite_true]
      rw [if_neg (by simp at room; omega)]
    simp only [List.foldl_cons]
    rw [ih one (by simp at room ⊢; omega) (fun x mem => invalid x (List.mem_cons_of_mem b mem))]
    simp only [List.length_cons]
    congr 1
    omega

theorem retry_drawing {pre later : List Edge} {nonce : ByteArray} {bad : List ByteArray}
    (started : (monAt installed pre).session.phase = .drawing nonce 0)
    (edges : ∀ e ∈ later, Receive.AttestDrawEdge e) (bound : bad.length < 8)
    (invalid : ∀ b ∈ bad, b.size = 32 ∧ Keys.decodeSecret Hpke.domain b = none)
    (draws : (rxAt installed later).draws = bad) :
    (monAt installed (pre ++ later)).session.phase = .drawing nonce bad.length := by
  rw [Receive.attest_draw_interval edges, draws]
  simpa using rejected_phase bad started (by simpa using bound) invalid

theorem retry_accepted {pre later : List Edge} {nonce : ByteArray} {bad : List ByteArray} {key scalar}
    (started : (monAt installed pre).session.phase = .drawing nonce 0)
    (edges : ∀ e ∈ later, Receive.AttestDrawEdge e) (bound : bad.length < 8)
    (invalid : ∀ b ∈ bad, b.size = 32 ∧ Keys.decodeSecret Hpke.domain b = none)
    (draws : (rxAt installed later).draws = bad ++ [key]) (size : key.size = 32)
    (decoded : Keys.decodeSecret Hpke.domain key = some scalar) :
    (monAt installed (pre ++ later)).session.phase = .nsm key := by
  rw [Receive.attest_draw_interval edges, draws, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have before := rejected_phase bad started (by simpa using bound) invalid
  rw [Receive.attest_draw_phase before key]
  simp [size, decoded]

/-- `attestPhase`'s proof, from the retry history. -/
theorem phase_of_retry {M : KernelState → Prop} (retry : AttestRetryHistory M) : AttestReturnPhase M := by
  intro h s w d u es c edge
  obtain ⟨pre, later, nonce, bad, split, started, edges, bound, invalid, order⟩ := retry edge
  rw [split, Receive.attest_draw_interval edges]
  rcases Receive.attest_phase_of_retry_draws started bound invalid order with nsm | ⟨n, drawing⟩
  · exact .inl nsm
  · exact .inr ⟨nonce, n, drawing⟩

/-- The transcript at an ATTEST completion: no draws before the interval,
the challenge is the interval's nonce, and the monitor phase is determined. -/
theorem retry_transcript_of_origin {M : KernelState → Prop} (retry : AttestRetryOrigin M)
    {h s w d u es c} (edge : AttestReturnEdge M h s w d u es c) :
    ∃ nonce, (∀ more, challenge (rxAt installed (h ++ more)) = some nonce) ∧
      ((∃ n, (monAt installed h).session.phase = .drawing nonce n ∧ sk (rxAt installed h) = none) ∨
        ∃ key scalar, (monAt installed h).session.phase = .nsm key ∧ sk (rxAt installed h) = some key ∧
          key.size = 32 ∧ Keys.decodeSecret Hpke.domain key = some scalar ∧
          ∃ pre later, h = pre ++ later ∧ (monAt installed pre).session.phase = .drawing nonce 0 ∧
            (∀ e ∈ later, Receive.AttestDrawEdge e) ∧
            ((monAt installed (pre ++ later)).session.phase = .nsm key)) := by
  obtain ⟨pre, later, nonce, bad, split, started, noEarly, chal, edges, bound, invalid, order⟩ := retry edge
  have alldraws : (rxAt installed h).draws = (rxAt installed later).draws := by
    rw [split, draws_append, noEarly, List.nil_append]
  refine ⟨nonce, fun more => challenge_of_frames_prefix (by
    rw [split, List.append_assoc]; exact frames_prefix pre (later ++ more)) chal, ?_⟩
  rcases order with rejected | ⟨key, scalar, accepted, size, decoded⟩
  · left
    exact ⟨bad.length, split ▸ retry_drawing started edges bound invalid rejected,
      sk_of_rejected (alldraws.trans rejected) invalid⟩
  · right
    have phase := retry_accepted started edges bound invalid accepted size decoded
    exact ⟨key, scalar, split ▸ phase, sk_of_retry (alldraws.trans accepted) bound invalid size decoded,
      size, decoded, pre, later, split, started, edges, phase⟩

/-! ## The expected NSM request -/

theorem ioctl_requests_nonempty {M h s w d u es c} (edge : AttestReturnEdge M h s w d u es c) (n16 : c.nr = 16) :
    (installed.nsm.observe ⟨s,d,u,es⟩).1 ≠ [] := by
  intro empty
  have eq : es = [] := edge.empty
  subst eq
  have emits := edge.emitting
  unfold Emitting at emits
  rw [edge.step] at emits
  exact emits (attest_ioctl_without_submission edge.call (attest_actor edge.site _ (call_actor edge.call)) n16 empty)

theorem attest_ioctl_expected_of_origin {M : KernelState → Prop} (retry : AttestRetryOrigin M)
    (nsmOk : AttestIoctlNsmOk M) : AttestIoctlExpected M := by
  intro h s w d u es c edge n16
  let e : Edge := ⟨s,d,u,es⟩
  obtain ⟨nonce, chal, phases⟩ := retry_transcript_of_origin retry edge
  have nonempty := ioctl_requests_nonempty edge n16
  obtain ⟨sameFrames, sameDraws⟩ := ioctl_transcript_inputs (h := h) (e := e) edge.call n16
  have skAfter : sk (rxAt installed (h ++ [e])) = sk (rxAt installed h) := by unfold sk; rw [sameDraws]
  have split : nsmRequests installed (history (h ++ [e])) =
      nsmRequests installed (history h) ++ (installed.nsm.observe e).1 := by
    simp [nsmRequests]
  rcases nsmOk edge n16 with none | ⟨n, key', pk', challengeAt, secretAt, publicAt, requests⟩
  · rw [split] at none
    exact (nonempty (List.append_eq_nil_iff.mp none).2).elim
  · have single : (installed.nsm.observe e).1 = [attestation n pk'] := by
      rw [split] at requests
      cases prior : nsmRequests installed (history h) with
      | nil => simpa [prior] using requests
      | cons r rs =>
        rw [prior] at requests
        exact (nonempty (List.append_eq_nil_iff.mp (List.cons.inj requests).2).2).elim
    have sameNonce : n = nonce := Option.some.inj (challengeAt.symm.trans (chal [e]))
    subst sameNonce
    rcases phases with ⟨_, _, none⟩ | ⟨key, scalar, phase, selected, _, _, pre, later, split, started, edges, ending⟩
    · rw [skAfter, none] at secretAt
      cases secretAt
    · have sameKey : key' = key := Option.some.inj (secretAt.symm.trans (skAfter.trans selected))
      subst sameKey
      obtain ⟨pk, publicKey, action⟩ := Receive.attest_expected_request started (by decide) edges ending
      have samePk : pk' = pk := Option.some.inj (publicAt.symm.trans publicKey)
      subst samePk
      exact ⟨key', attestation n pk', phase, split ▸ action, single⟩

/-! ## Monitor validity -/

theorem nsm_draw_step (t : Session) {key : ByteArray} (phase : t.phase = .nsm key) (b : ByteArray) :
    step t (.draw b) = t := by
  rcases t with ⟨life, ph, buf, acts⟩
  cases phase
  rfl

/-- In the `.nsm` phase a completed or interrupted getrandom leaves the
monitor unchanged. -/
theorem nsm_draw_observe {a : Monitor} {e : Edge} {c : Call} {key : ByteArray}
    (call : e.call = some c) (parent : c.tid = pid1) (random : c.nr = 318)
    (output : e.events.filterMap installed.vsock.output = [])
    (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests)
    (phase : a.session.phase = .nsm key) : observe installed a e = a := by
  cases res : c.result with
  | none => simp [observe, call, output, nsm_silent log, parent, random, res, Id.run, bind, pure, forIn]
  | some n =>
    simp [observe, call, output, nsm_silent log, parent, random, res, phase, Id.run, bind, pure, forIn]
    unfoldFeed
    simp [nsm_draw_step a.session phase, phase, Id.run, pure]

theorem draw_log {M : KernelState → Prop} (census : AttestSiteSteps M) {h s w d u es c}
    (edge : AttestReturnEdge M h s w d u es c) (n318 : c.nr = 318) :
    u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
  apply Classical.byContradiction
  intro changed
  obtain ⟨_, _, logged⟩ := census edge.inv edge.machine edge.network edge.turn edge.site edge.step
  obtain ⟨c', some, n16⟩ := logged changed
  rw [edge.call] at some
  cases some
  rw [n318] at n16
  cases n16

/-! ## Refinement -/

private def LoadingKey (a : Monitor) (k : ByteArray) : Prop :=
  a.session.phase = .load k ∨ ∃ f, a.session.phase = .sending f (.load k)

/-- `AttestReturnRefinement.return_observations` without the drawing-phase
premise: a getrandom completion in the `.nsm` phase leaves the monitor as it was. -/
theorem return_observations {M h s w d u es c} (edge : AttestReturnEdge M h s w d u es c)
    (census : AttestSiteSteps M) (phases : AttestReturnPhase M) (ioctls : AttestIoctlExpected M) :
    let e : Edge := ⟨s,d,u,es⟩
    let next := monAt installed (h ++ [e])
    next.attempts = (monAt installed h).attempts ∧
    ∀ key, LoadingKey next key → ∃ raw doc, raw ∈ (installed.nsm.observe e).2 ∧
      document raw = some doc ∧ (monAt installed h).session.phase = .nsm key := by
  let e : Edge := ⟨s,d,u,es⟩
  let a := monAt installed h
  have pid := attest_actor edge.site c.tid (call_actor edge.call)
  have output : e.events.filterMap installed.vsock.output = [] := by simp [e,edge.empty]
  rcases edge.number with nr | nr
  · obtain ⟨key,req,phase,expected,request⟩ := ioctls edge nr
    cases obs : installed.nsm.observe e with
    | mk reqs replies =>
      have one := nsm_replies_le_one e
      change (installed.nsm.observe e).1 = [req] at request
      rw [obs] at one request
      simp only at one request
      subst reqs
      dsimp only
      change (monAt installed (h ++ [e])).attempts = a.attempts ∧ _
      rw [monAt_snoc]
      match replies, one with
      | [], _ =>
        rw [attest_submission_without_response edge.call pid nr output obs phase expected]
        refine ⟨rfl,?_⟩
        intro k loading
        rcases loading with atLoad | ⟨f,atLoad⟩ <;> change a.session.phase = _ at atLoad <;>
          rw [show a.session.phase = .nsm key from phase] at atLoad <;> contradiction
      | [raw], _ =>
        rw [attest_submission_with_response edge.call pid nr output obs phase expected]
        refine ⟨rfl,?_⟩
        intro k loading
        have newPhase := attest_response_phase phase raw
        rcases loading with atLoad | ⟨f,atLoad⟩ <;> change (step a.session (.nsm raw)).phase = _ at atLoad <;>
          rw [show (step a.session (.nsm raw)).phase = _ from newPhase] at atLoad <;>
          cases decoded : document raw <;> rw [decoded] at atLoad <;> try contradiction
        cases atLoad
        exact ⟨raw,_,by change raw ∈ (installed.nsm.observe e).2; rw [obs]; exact List.mem_cons_self,decoded,phase⟩
  · have log : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := draw_log census edge nr
    dsimp only
    rcases phases edge with ⟨key, nsm⟩ | ⟨nonce, n, phase⟩
    · have same : observe installed a e = a := nsm_draw_observe edge.call pid nr output log nsm
      change (monAt installed (h ++ [e])).attempts = a.attempts ∧ _
      rw [monAt_snoc, show observe installed (monAt installed h) e = _ from same]
      refine ⟨rfl,?_⟩
      intro k loading
      rcases loading with atLoad | ⟨f,atLoad⟩ <;> change a.session.phase = _ at atLoad <;>
        rw [show a.session.phase = .nsm key from nsm] at atLoad <;> contradiction
    cases res : c.result with
    | none =>
      have same : observe installed a e = a := by
        simp [observe,edge.call,output,nsm_silent (e := e) log,pid,nr,res,Id.run,bind,pure,forIn,e]
      change (monAt installed (h ++ [e])).attempts = a.attempts ∧ _
      rw [monAt_snoc,show observe installed (monAt installed h) e = _ from same]
      refine ⟨rfl,?_⟩
      intro k loading
      rcases loading with atLoad | ⟨f,atLoad⟩ <;> change a.session.phase = _ at atLoad <;>
        rw [show a.session.phase = .drawing nonce n from phase] at atLoad <;> contradiction
    | some result =>
      have acted := (Receive.attest_completed_draw_monitor (e := e) edge.call pid nr res output log phase).1
      change (monAt installed (h ++ [e])).attempts = a.attempts ∧ _
      rw [acted]
      refine ⟨rfl,?_⟩
      intro k loading
      rcases loading with atLoad | ⟨f,atLoad⟩ <;>
        change (step a.session (.draw _)).phase = _ at atLoad <;>
        rw [Receive.attest_draw_phase phase] at atLoad <;> repeat' first | contradiction | split at atLoad

/-- After a valid NSM response the transcript selects the key the monitor drew. -/
theorem response_selected_of_origin {M : KernelState → Prop} (census : AttestSiteSteps M) (retry : AttestRetryOrigin M)
    {h s w d u es c key raw} (edge : AttestReturnEdge M h s w d u es c)
    (seen : raw ∈ (installed.nsm.observe ⟨s,d,u,es⟩).2)
    (phase : (monAt installed h).session.phase = .nsm key) :
    sk (rxAt installed (h ++ [⟨s,d,u,es⟩])) = some key ∧ key.size = 32 := by
  have n16 : c.nr = 16 := by
    rcases edge.number with n16 | n318
    · exact n16
    · rw [nsm_silent (e := ⟨s,d,u,es⟩) (draw_log census edge n318)] at seen
      simp at seen
  obtain ⟨_, sameDraws⟩ := ioctl_transcript_inputs (h := h) (e := ⟨s,d,u,es⟩) edge.call n16
  have skAfter : sk (rxAt installed (h ++ [⟨s,d,u,es⟩])) = sk (rxAt installed h) := by unfold sk; rw [sameDraws]
  obtain ⟨nonce, _, phases⟩ := retry_transcript_of_origin retry edge
  rcases phases with ⟨n, drawing, _⟩ | ⟨key', _, nsm, selected, size, _⟩
  · rw [drawing] at phase
    cases phase
  · rw [nsm] at phase
    injection phase with same
    subst same
    exact ⟨skAfter.trans selected, size⟩

/-- The ioctl header history from the two program values at the marked
length load (the `encoder` premise of `attest_cuts_of_operands`). -/
theorem attest_header_of_operands (coverage : GateTransferCoverage) (machine : Receive.ReachedMachineInv)
    (issued : SavedEntryIssue)
    (operands : ∀ {h s w i target events}, Invariant installed h s w → Control.selected s → s.RIP = 0x402eb8 →
      Engine.step P s (.run i) = .next target events →
      memLoad s.external 0x447a60 64 = 143 ∧ s.regValue .rbx = 0x44e040)
    {h s w d u es c} (edge : AttestReturnEdge MachineInv h s w d u es c) (nr : c.nr = 16) :
    AttestIoctlHistory h s := by
  obtain ⟨pre,load,tail,cut,mark,recover⟩ := attest_return_header_cut coverage machine issued edge nr
  obtain ⟨v,src⟩ := edge.inv.prefix pre.length load (by simp [cut])
  have snap : Invariant installed pre load.before v := by simpa [cut] using src
  obtain ⟨i,choice,active,pc⟩ := parentInstruction_source mark
  obtain ⟨step,_⟩ := last_segment (e := load) (cut ▸ edge.inv.reached)
  obtain ⟨len,ptr⟩ := operands snap active pc (choice ▸ step)
  exact recover len ptr

/-- `attest_refinement_of_buffers` from the retry history: the drawing-phase
and expected-request premises are discharged, the header comes from the length
load operands, and of the key facts only the retained bytes remain. Open
premises: `origin`; `operands` (= `attest_cuts_of_operands`'s `encoder`);
`buffer` (`attest_draw_buffer_of_table` from the table clause); `machine`
(machine control after the getrandom / NSM ioctl reply); `retained` (the
accepted scalar at 0x451040 after the response). -/
theorem attest_refinement_of_origin (coverage : GateTransferCoverage) (reached : Receive.ReachedMachineInv)
    (issued : SavedEntryIssue) (census : AttestSiteSteps MachineInv) (retry : AttestRetryOrigin MachineInv)
    (nsmOk : AttestIoctlNsmOk MachineInv)
    (operands : ∀ {h s w i target events}, Invariant installed h s w → Control.selected s → s.RIP = 0x402eb8 →
      Engine.step P s (.run i) = .next target events →
      memLoad s.external 0x447a60 64 = 143 ∧ s.regValue .rbx = 0x44e040)
    (buffer : ∀ {h s w d u es c}, AttestReturnEdge MachineInv h s w d u es c → c.nr = 318 →
      0x408000 ≤ c.args.arg1.toNat ∧ c.args.arg1.toNat + (Getrandom.Arguments.decode c.args).count ≤ 0x554728)
    (machine : ∀ {h s w d u es c}, AttestReturnEdge MachineInv h s w d u es c →
      Control.MachineControl (h ++ [⟨s,d,u,es⟩]) u)
    (retained : ∀ {h s w d u es c key raw doc}, AttestReturnEdge MachineInv h s w d u es c →
      raw ∈ (installed.nsm.observe ⟨s,d,u,es⟩).2 → document raw = some doc →
      (monAt installed h).session.phase = .nsm key → bytesAt u 0x451040 key) :
    AttestReturnRefinement MachineInv := by
  have header {h s w d u es c} (edge : AttestReturnEdge MachineInv h s w d u es c) (nr : c.nr = 16) :
      AttestIoctlHistory h s := attest_header_of_operands coverage reached issued operands edge nr
  intro h s w d u es c edge
  have pid := attest_actor edge.site c.tid (call_actor edge.call)
  obtain ⟨attempts,witness⟩ := return_observations edge census (phase_of_retry retry.history)
    (attest_ioctl_expected_of_origin retry nsmOk)
  have frame := attest_return_frame issued edge (header edge) (buffer edge)
  have reply : ∃ answers, d = .reply answers := by
    rcases edge.number with nr | nr
    · obtain ⟨ans,eq,_⟩ := Receive.attest_history_submitted_driver edge nr (header edge nr)
      exact ⟨ans,eq⟩
    · exact (Receive.attest_draw_reply_active issued edge.inv edge.machine edge.step edge.call pid nr).1
  obtain ⟨ans,rfl⟩ := reply
  obtain ⟨live,pc⟩ := attest_handler_return_pc edge.inv edge.machine edge.step edge.call pid edge.number
  have ret : u.RIP = 0x4000f8 ∨ u.RIP = 0x400157 := by split at pc <;> simp_all
  apply attest_live_refinement (e := ⟨s,.reply ans,u,es⟩) edge.inv live ret edge.call pid edge.number
    ((edge_actor ..).trans ((call_actor edge.call).trans (congrArg some pid))) edge.empty attempts frame.tasks
    (fun tid _ => by simp only [KernelData.process?,frame.processes]) frame.taskDomain
    (fun _ row => frame.processes ▸ row) (machine edge)
  intro key _ load
  obtain ⟨raw,doc,seen,decoded,prior⟩ := witness key load
  obtain ⟨selected,size⟩ := response_selected_of_origin census retry edge seen prior
  exact attest_key_at_response seen decoded selected size (retained edge seen decoded prior)

/-! ## The getrandom destination -/

end ProvableZdr.Gate.Proof.Pid1Crypto
