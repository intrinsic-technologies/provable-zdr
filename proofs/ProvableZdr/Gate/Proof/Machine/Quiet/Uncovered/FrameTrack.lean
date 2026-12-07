import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.FrameIdle
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ReadyPost
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.FrameRawLive
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentDocAuthorization
import ProvableZdr.Gate.Contracts.Reply.Complete
import ProvableZdr.Gate.Contracts.Wire.Accounting
import ProvableZdr.Gate.Contracts.Wire.Frames

/-! # The session stream on a record boundary at a frame CALL

From the boot ingress edge on, each edge appends the bytes the monitor counts to the session
stream (`FrameRawLive.raw_tail`). This file follows the monitor along that tail:
* `scan_send`, `scan_idle`: the stream loop counts the next slice of the frame in flight, and
  meets no stream outside a send.
* `observe_send`: after its streams, an edge that starts in a send ends still sending with the
  same count, or terminal, or with the whole frame counted and the count cleared.
* `Track`: the session stream is the frames sent so far, then the counted prefix of the frame in
  flight (`track_step`); once one of them is READY or a reply, the session is past READY
  (`ReadyPost.Past`).
* `frame_boundary`: at a prefix that starts a send with no byte counted, and from which the
  session sends throughout, the stream ends on a record boundary.
* `frame_sealed`: at a frame CALL with no byte counted, a READY or reply frame among the complete
  frames puts the session past READY. -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.FrameTrack
open Spec Spec.Gate
open FrameIdle (Sends peerOf Completes)
open Contracts.Reply (scanStreams joinPackets packets accepted_slice valid_before_accept)
open Contracts.Attempt (modifyAttempt_def feed_def requestStep_def fileStep_def modifyAttempt_session
  advance_def pause_def reading_def step_eq_advance)
open Launch (isTerminalPhase isTerminalPhase_step)

set_option quotPrecheck false
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep
local notation "Advance" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading

private theorem id_pure {α : Type} (x : α) : (pure x : Id α) = x := rfl

/-! ## The streams the monitor scans -/

/-- The bytes of the stream operations, in order. -/
def opBytes (ops : List SocketOp) : List ByteArray :=
  ops.filterMap fun
    | .stream _ bs => some bs
    | _ => none

/-- One scanned operation. -/
def scanOne (sock : Option Nat) (peer : Option (Nat × Nat)) (a : Monitor) : SocketOp → Monitor
  | .stream id bs =>
    if a.terminalKill || sock != some id then {a with valid := false}
    else if peer == some (3,5000) then acceptBytes a bs
    else if peer != some (3,9000) then {a with valid := false} else a
  | _ => a

theorem opBytes_stream (id bs rest) : opBytes (.stream id bs :: rest) = bs :: opBytes rest := rfl

theorem opBytes_skip {op : SocketOp} (rest) (no : ∀ id bs, op ≠ .stream id bs) :
    opBytes (op :: rest) = opBytes rest := by
  cases op <;> first | rfl | exact (no _ _ rfl).elim

theorem op_cases (op : SocketOp) : (∃ id bs, op = .stream id bs) ∨ ∀ id bs, op ≠ .stream id bs := by
  cases op with
  | stream id bs => exact .inl ⟨id, bs, rfl⟩
  | _ => exact .inr (by intro _ _ h; cases h)

theorem scanOne_skip (sock peer a) {op : SocketOp} (no : ∀ id bs, op ≠ .stream id bs) :
    scanOne sock peer a op = a := by
  cases op <;> first | rfl | exact (no _ _ rfl).elim

theorem scan_cons (sock peer op rest a) :
    scanStreams sock peer (op :: rest) a = scanStreams sock peer rest (scanOne sock peer a op) := by
  cases op with
  | stream id bs =>
    by_cases mismatch : a.terminalKill = true ∨ sock ≠ some id
    · simp [scanStreams, scanOne, mismatch]
    · have eq : sock = some id := Classical.byContradiction fun bad => mismatch (.inr bad)
      have alive : a.terminalKill = false := by
        cases t : a.terminalKill
        · rfl
        · exact (mismatch (.inl t)).elim
      by_cases session : peer = some (3,5000)
      · simp [scanStreams, scanOne, eq, alive, session]
      · by_cases beat : peer = some (3,9000)
        · simp [scanStreams, scanOne, eq, alive, beat]
        · simp [scanStreams, scanOne, eq, alive, session, beat]
  | _ => simp [scanStreams, scanOne]

/-- The monitor's stream loop is a scan of the edge's socket operations. -/
theorem packets_scan (m : Model) (a : Monitor) (e : Edge) :
    packets m a e = scanStreams ((e.call.bind e.callFile).bind m.vsock.socketId) (peerOf m e)
      (e.events.filterMap m.vsock.output) a := rfl

theorem scanOne_session (sock peer a op) : (scanOne sock peer a op).session = a.session := by
  cases op with
  | stream id bs =>
    simp only [scanOne]
    split
    · rfl
    · split
      · exact FrameIdle.accept_session a bs
      · split <;> rfl
  | _ => rfl

theorem scan_session (sock peer ops a) : (scanStreams sock peer ops a).session = a.session := by
  induction ops generalizing a with
  | nil => rfl
  | cons op rest ih => rw [scan_cons, ih, scanOne_session]

theorem scanOne_valid (sock peer a op) (ok : (scanOne sock peer a op).valid = true) : a.valid = true := by
  cases op with
  | stream id bs =>
    simp only [scanOne] at ok
    split at ok
    · simp at ok
    · split at ok
      · exact valid_before_accept ok
      · split at ok
        · simp at ok
        · exact ok
  | _ => exact ok

theorem scan_valid (sock peer ops a) (ok : (scanStreams sock peer ops a).valid = true) : a.valid = true := by
  induction ops generalizing a with
  | nil => exact ok
  | cons op rest ih =>
    rw [scan_cons] at ok
    exact scanOne_valid _ _ _ _ (ih _ ok)

/-- Away from the session peer the scan counts nothing. -/
theorem scan_other (sock) {peer : Option (Nat × Nat)} (other : peer ≠ some (3,5000)) (ops a) :
    (scanStreams sock peer ops a).sentBytes = a.sentBytes := by
  induction ops generalizing a with
  | nil => rfl
  | cons op rest ih =>
    rw [scan_cons, ih]
    cases op with
    | stream id bs =>
      simp only [scanOne]
      split
      · rfl
      · split
        · rename_i _ same
          exact (other (by simpa using same)).elim
        · split <;> rfl
    | _ => rfl

theorem accept_invalid {a : Monitor} (ns : ¬ Sends a.session.phase) (bs : ByteArray) :
    (acceptBytes a bs).valid = false := by
  unfold acceptBytes
  simp only [Id.run]
  split
  · rename_i heq
    exact (ns ⟨_, _, heq⟩).elim
  · rfl

/-- Outside a send, a valid scan at the session peer meets no stream. -/
theorem scan_idle (sock) (ops : List SocketOp) {a : Monitor} (ns : ¬ Sends a.session.phase)
    (ok : (scanStreams sock (some (3,5000)) ops a).valid = true) : opBytes ops = [] := by
  induction ops generalizing a with
  | nil => rfl
  | cons op rest ih =>
    rw [scan_cons] at ok
    rcases op_cases op with ⟨id, bs, rfl⟩ | no
    · exfalso
      have v := scan_valid _ _ _ _ ok
      simp only [scanOne] at v
      split at v
      · simp at v
      · simp only [beq_self_eq_true, ite_true, accept_invalid ns] at v
        exact Bool.noConfusion v
    · rw [opBytes_skip _ no]
      rw [scanOne_skip _ _ _ no] at ok
      exact ih ns ok

theorem accept_count {a : Monitor} {f nx} (phase : a.session.phase = .sending f nx) (bs : ByteArray) :
    (acceptBytes a bs).sentBytes = a.sentBytes + bs.size := by
  unfold acceptBytes
  simp only [phase, Id.run]
  repeat' split
  all_goals first
    | rfl
    | (simp [id_pure, FrameIdle.modify_sent]; done)
    | (rw [modifyAttempt_def]; split <;> rfl)

/-- During a send, a valid scan at the session peer counts a slice of the frame. -/
theorem scan_send (sock) (ops : List SocketOp) {a : Monitor} {f nx} (phase : a.session.phase = .sending f nx)
    (room : a.sentBytes ≤ f.encode.size) (ok : (scanStreams sock (some (3,5000)) ops a).valid = true) :
    a.sentBytes ≤ (scanStreams sock (some (3,5000)) ops a).sentBytes ∧
      (scanStreams sock (some (3,5000)) ops a).sentBytes ≤ f.encode.size ∧
      joinPackets (opBytes ops) = f.encode.extract a.sentBytes (scanStreams sock (some (3,5000)) ops a).sentBytes := by
  induction ops generalizing a with
  | nil =>
    refine ⟨Nat.le_refl _, room, ?_⟩
    show ByteArray.empty = f.encode.extract a.sentBytes a.sentBytes
    exact ByteArray.extract_same.symm
  | cons op rest ih =>
    rw [scan_cons] at ok ⊢
    rcases op_cases op with ⟨id, bs, rfl⟩ | no
    · by_cases mismatch : a.terminalKill = true ∨ sock ≠ some id
      · have v := scan_valid _ _ _ _ ok
        simp [scanOne, mismatch] at v
      · have eq : sock = some id := Classical.byContradiction fun bad => mismatch (.inr bad)
        have alive : a.terminalKill = false := by
          cases t : a.terminalKill
          · rfl
          · exact (mismatch (.inl t)).elim
        have one : scanOne sock (some (3,5000)) a (.stream id bs) = acceptBytes a bs := by
          simp [scanOne, eq, alive]
        rw [one] at ok ⊢
        have v := scan_valid _ _ _ _ ok
        obtain ⟨fits, copy⟩ := accepted_slice phase v
        have count := accept_count phase bs
        obtain ⟨le, limit, join⟩ := ih (a := acceptBytes a bs) (by rw [FrameIdle.accept_session]; exact phase)
          (by rw [count]; exact fits) ok
        rw [count] at le join
        refine ⟨by omega, limit, ?_⟩
        have cut := ByteArray.extract_eq_extract_append_extract (a := f.encode) (a.sentBytes + bs.size)
          (Nat.le_add_right _ _) le
        rw [opBytes_stream, joinPackets, join, cut, ← copy]
    · rw [opBytes_skip _ no]
      rw [scanOne_skip _ _ _ no] at ok ⊢
      exact ih phase room ok


/-! ## The rest of an edge after its streams -/

theorem modify_valid (a : Monitor) (f : Attempt → Attempt) : (ModifyAttempt a f).valid = a.valid := by
  rw [modifyAttempt_def]; split <;> rfl

/-- `feed` keeps validity or rejects. -/
theorem feed_valid (a : Monitor) (i : Input) : (Feed a i).valid = true → a.valid = true := by
  rw [feed_def]
  simp only [Id.run]
  repeat' split
  all_goals first
    | exact id
    | (intro h; simp [id_pure, modify_valid] at h; done)
    | (intro h; simp_all [id_pure, modify_valid]; done)

/-- A `.sent false` from a send pauses. -/
theorem step_sent_false {s : Session} {f nx} (hp : s.phase = .sending f nx) :
    isTerminalPhase (step s (.sent false)).phase = true := by
  have adv : (Advance s (.sent false)).phase = .truncating := by
    rw [advance_def]; simp [hp, pause_def]
  have rd : Reading (Advance s (.sent false)).phase = false := by
    rw [adv]; first | rfl | simp [reading_def]
  rw [step_eq_advance s _ rd, adv]; rfl

/-- A property of the session and the count that `feed` keeps on every input but `.sent`. -/
structure KeepsNS (P : Monitor → Prop) : Prop where
  congr : ∀ {a b : Monitor}, P a → b.session = a.session → b.sentBytes = a.sentBytes → P b
  feed : ∀ {a : Monitor} (i : Input), (∀ c, i ≠ .sent c) → P a → P (Feed a i)

theorem KeepsNS.modify {P : Monitor → Prop} (K : KeepsNS P) {a : Monitor} (h : P a) (f : Attempt → Attempt) :
    P (ModifyAttempt a f) :=
  K.congr h (modifyAttempt_session a f) (FrameIdle.modify_sent a f)

local macro "nosent" : tactic => `(tactic| (intro c hc; first | cases hc | (split at hc <;> cases hc) | simp at hc))

local macro "keepsns_leaf " K:ident h:ident : tactic => `(tactic| first
  | exact $h
  | exact ($K).congr $h rfl rfl
  | exact ($K).modify $h _
  | exact ($K).feed _ (by nosent) $h
  | exact ($K).feed _ (by nosent) (($K).modify $h _)
  | exact ($K).feed _ (by nosent) (($K).feed _ (by nosent) $h)
  | exact ($K).feed _ (by nosent) (($K).congr (($K).modify $h _) rfl rfl)
  | exact ($K).congr (($K).feed _ (by nosent) $h) rfl rfl
  | exact ($K).feed _ (by nosent) (($K).congr $h rfl rfl)
  | exact ($K).feed _ (by nosent) (($K).congr (($K).feed _ (by nosent) $h) rfl rfl))

set_option maxHeartbeats 2000000 in
theorem KeepsNS.requestStep {P : Monitor → Prop} (K : KeepsNS P) {a : Monitor} {q : Attempt} {e : Edge}
    {c : Call} {n : Int} (h : P a) : P (RequestStep a q e c n) := by
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  repeat' split
  all_goals keepsns_leaf K h

theorem KeepsNS.fileStep {P : Monitor → Prop} (K : KeepsNS P) {a : Monitor} {e : Edge} {c : Call} {n : Int}
    (h : P a) : P (FileStep a e c n) := by
  rw [fileStep_def]
  simp only [Id.run]
  repeat' split
  all_goals keepsns_leaf K h

/-- Within an edge, after its streams: the session still sends the frame with the count the
streams left, or it is terminal. -/
def Inner (f : Frame) (nx : Phase) (sb : Nat) (b : Monitor) : Prop :=
  (b.session.phase = .sending f nx ∧ b.sentBytes = sb) ∨ isTerminalPhase b.session.phase = true

theorem inner_keeps (f nx sb) : KeepsNS (Inner f nx sb) where
  congr {a b} h ses sent := by
    unfold Inner at h ⊢
    rw [ses, sent]; exact h
  feed {a} i ns h := by
    unfold Inner at h ⊢
    rw [FrameIdle.feed_session]
    rcases h with ⟨hp, hs⟩ | term
    · rcases FrameIdle.step_sending hp i ns with same | term
      · exact .inl ⟨same, by rw [FrameIdle.feed_keep a i (.inr ns)]; exact hs⟩
      · exact .inr term
    · exact .inr (isTerminalPhase_step i term)

/-- After an edge that starts in a send: a valid monitor still sends the frame with the count the
streams left, or is terminal, or completed the frame and cleared the count. -/
@[irreducible] def SendOk (f : Frame) (nx : Phase) (sb : Nat) (r : Monitor) : Prop :=
  r.valid = true → Inner f nx sb r ∨ (sb = f.encode.size ∧ r.sentBytes = 0 ∧
    ∃ s : Session, s.phase = .sending f nx ∧ r.session = step s (.sent true))

theorem ok_of {f nx sb} {r : Monitor} (h : Inner f nx sb r) : SendOk f nx sb r := by
  unfold SendOk; exact fun _ => .inl h

theorem ok_invalid {f nx sb} {r : Monitor} (h : r.valid = false) : SendOk f nx sb r := by
  unfold SendOk; intro v; rw [h] at v; cases v

theorem ok_sent {b : Monitor} {f nx sb} (hb : Inner f nx sb b) {frame nx'}
    (hp : b.session.phase = .sending frame nx') (complete : Bool) :
    SendOk f nx sb (Feed {b with valid := b.valid && (!complete || b.sentBytes == frame.encode.size)}
      (.sent complete)) := by
  unfold SendOk
  intro ok
  rcases hb with ⟨hp', hs⟩ | term
  · rw [hp'] at hp
    cases hp
    have pre := feed_valid _ _ ok
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at pre
    cases complete with
    | false =>
      refine .inl (.inr ?_)
      rw [FrameIdle.feed_session]
      exact step_sent_false (s := b.session) hp'
    | true =>
      refine .inr ⟨?_, FrameIdle.feed_reset
        (a := {b with valid := b.valid && (!true || b.sentBytes == f.encode.size)}) hp' true,
        b.session, hp', FrameIdle.feed_session _ _⟩
      rcases pre.2 with bad | full
      · cases bad
      · rw [← hs]; exact full
  · rw [hp] at term
    simp [isTerminalPhase] at term

theorem bind_with {P Q : Monitor → Prop} (v : Id Monitor) (k : Monitor → Id Monitor) (hv : Q v)
    (hk : ∀ b, Q b → P (k b)) : P (bind v k) := hk v hv

theorem send_have_jp1 {P Q : Monitor → Prop} {v : PUnit → Monitor → Id Monitor}
    {body : (PUnit → Monitor → Id Monitor) → Id Monitor} (hv : ∀ r b, Q b → P (v r b))
    (hb : ∀ J : PUnit → Monitor → Id Monitor, (∀ r b, Q b → P (J r b)) → P (body J)) :
    P (have J := v; body J) := hb v hv

open Lean Meta Elab Tactic in
/-- On `P (have J := v; b)` with a join point taking the monitor, carry `q` on its argument. -/
elab "send_have_step " q:term : tactic => do
  let g ← getMainGoal
  g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let .app pred arg := tgt | throwError "send_have_step: expected a monitor predicate"
  let (v, body) ← match arg with
    | .letE n t v b _ => pure (v, Expr.lam n t b .default)
    | _ =>
      if arg.isAppOfArity ``letFun 4 then pure (arg.getArg! 2, arg.getArg! 3)
      else throwError "send_have_step: not a have"
  let qe ← Tactic.elabTerm q none
  let e ← mkAppOptM ``send_have_jp1 #[some pred, some qe, some v, some body]
  replaceMainGoal (← g.apply e)

set_option maxHeartbeats 4000000 in
/-- An edge that starts in a send ends sending the frame with the count its streams left, or
terminal, or with the whole frame counted and the count cleared. -/
theorem observe_send {m : Model} {a : Monitor} {e : Edge} {f nx} (phase : a.session.phase = .sending f nx) :
    SendOk f nx (packets m a e).sentBytes (observe m a e) := by
  have h0 : Inner f nx (packets m a e).sentBytes (packets m a e) :=
    .inl ⟨by rw [packets_scan, scan_session]; exact phase, rfl⟩
  generalize (packets m a e).sentBytes = sb at h0 ⊢
  have K := inner_keeps f nx sb
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine bind_with _ _ h0 ?_
  intro b hb
  inv_have_step
  split
  send_have_step (Inner f nx sb)
  · intro r b hb
    refine FrameIdle.inv_bind_forIn_mem (P := SendOk f nx sb) (Q := Inner f nx sb) _ _ _ _ hb ?_ ?_
    · intro raw _ b' hb'
      exact K.feed (.nsm raw) (by nosent) hb'
    · intro b hb
      repeat' (first
        | inv_have_step
        | inv_ite_step
        | inv_pure_step
        | (intro)
        | (split))
      all_goals first
        | exact ok_of (K.fileStep hb)
        | exact ok_of (K.requestStep hb)
        | exact ok_invalid rfl
        | exact ok_sent hb (by assumption) _
        | (apply ok_of; keepsns_leaf K hb)
        | (apply_assumption)
  · intro J hJ
    split
    · repeat inv_have_step
      exact hJ _ _ (K.congr hb rfl rfl)
    · exact hJ _ _ hb


/-! ## The session stream from the boot ingress -/

open Contracts.Wire (stream records_stream stream_snoc stream_list bytes_list)
open LinuxUser LinuxUserProofs

theorem stream_size (fs : List Frame) : (stream fs).size = encodedLength fs := by
  unfold encodedLength
  rw [← stream_list, bytes_list]
  simp

theorem counted_def (m : Model) (y : Edge) : FrameRawLive.counted m y =
    if peerOf m y = some (3,5000) then joinPackets (opBytes (y.events.filterMap m.vsock.output)) else .empty :=
  rfl

/-- A frame the session sends has an encodable body. -/
theorem sending_fits {g s w} (inv : Invariant installed g s w) {f nx}
    (phase : (monAt installed g).session.phase = .sending f nx) : f.body.size < 2^32 := by
  have prov := Pid1Entries.Reply.prov_monAt g
  rw [phase] at prov
  rcases prov with ⟨rfl, -⟩ | ⟨kind, -⟩ | ⟨keys, sealed, -⟩ | ⟨keys, i, plain, sealed, -⟩
  · decide
  · obtain ⟨raw, doc, -, decoded, rfl⟩ := isDoc_of_sending inv phase kind
    have := (Contracts.Wire.document_size decoded)
    show doc.size < 2^32
    omega
  · rw [ready_size sealed]; decide
  · rw [(reply_size sealed).2]; decide

/-- The frame kinds with a nonce: READY and the reply. -/
def SealedKind (f : Frame) : Prop := f.kind = 0x85 ∨ f.kind = 0x82

/-- The session stream is the frames sent so far, then the counted prefix of the frame in flight;
or the session is terminal. Once READY or a reply is among the frames sent, the session is past
READY. -/
def Track (g : List Edge) : Prop :=
  isTerminalPhase (monAt installed g).session.phase = true ∨
  ∃ fs : List Frame, (∀ f ∈ fs, f.body.size < 2^32) ∧
    (¬ Sends (monAt installed g).session.phase → rawAt installed g = stream fs) ∧
    (∀ f nx, (monAt installed g).session.phase = .sending f nx →
      (monAt installed g).sentBytes ≤ f.encode.size ∧
      rawAt installed g = stream fs ++ f.encode.extract 0 (monAt installed g).sentBytes) ∧
    (∀ f ∈ fs, SealedKind f → ReadyPost.Past (monAt installed g).session.phase)

/-- On a record boundary with no byte of a send counted. -/
theorem track_boundary {g fs} (bounded : ∀ f ∈ fs, f.body.size < 2^32)
    (raw : rawAt installed g = stream fs)
    (zero : Sends (monAt installed g).session.phase → (monAt installed g).sentBytes = 0)
    (sealed : ∀ f ∈ fs, SealedKind f → ReadyPost.Past (monAt installed g).session.phase) :
    Track g := by
  refine .inr ⟨fs, bounded, fun _ => raw, fun f nx hp => ?_, sealed⟩
  rw [zero ⟨f, nx, hp⟩, ByteArray.extract_same, ByteArray.append_empty]
  exact ⟨Nat.zero_le _, raw⟩

private theorem mon_snoc (g : List Edge) (e : Edge) :
    monAt installed (g ++ [e]) =
      {observe installed (monAt installed g) e with pos := (monAt installed g).pos + 1} := by
  rw [FrameIdle.monAt_append]; rfl

/-- One edge of the serving tail keeps the track. -/
theorem track_step {g y s w} (inv : Invariant installed g s w)
    (valid : (monAt installed (g ++ [y])).valid = true)
    (raw : rawAt installed (g ++ [y]) = rawAt installed g ++ FrameRawLive.counted installed y)
    (track : Track g) : Track (g ++ [y]) := by
  by_cases termA : isTerminalPhase (monAt installed g).session.phase = true
  · exact .inl (FrameIdle.terminal_suffix [y] termA)
  rcases track with term | ⟨fs, bounded, idle, send, sealed⟩
  · exact (termA term).elim
  have sealedY : ∀ f ∈ fs, SealedKind f → ReadyPost.Past (monAt installed (g ++ [y])).session.phase :=
    fun f mem k => ReadyPost.past_suffix [y] (sealed f mem k)
  have vR : (observe installed (monAt installed g) y).valid = true := by
    rw [mon_snoc] at valid; exact valid
  have vB : (packets installed (monAt installed g) y).valid = true :=
    Contracts.Reply.valid_before_packets valid
  have ps := packets_scan installed (monAt installed g) y
  by_cases snd : Sends (monAt installed g).session.phase
  · obtain ⟨f, nx, hp⟩ := snd
    obtain ⟨room, rawA⟩ := send f nx hp
    -- The streams count the next slice of the frame.
    have cnt : FrameRawLive.counted installed y =
          f.encode.extract (monAt installed g).sentBytes (packets installed (monAt installed g) y).sentBytes ∧
        (monAt installed g).sentBytes ≤ (packets installed (monAt installed g) y).sentBytes ∧
        (packets installed (monAt installed g) y).sentBytes ≤ f.encode.size := by
      by_cases peer : peerOf installed y = some (3,5000)
      · rw [ps, peer] at vB ⊢
        obtain ⟨le, lim, join⟩ := scan_send _ _ hp room vB
        refine ⟨?_, le, lim⟩
        rw [counted_def, ite_eq_left peer]
        exact join
      · rw [ps, scan_other _ peer]
        rw [counted_def, ite_eq_right peer, ByteArray.extract_same]
        exact ⟨rfl, Nat.le_refl _, room⟩
    obtain ⟨cnt, le, lim⟩ := cnt
    have rawB : rawAt installed (g ++ [y]) =
        stream fs ++ f.encode.extract 0 (packets installed (monAt installed g) y).sentBytes := by
      rw [raw, rawA, cnt, ByteArray.append_assoc, ByteArray.extract_append_extract, Nat.min_eq_left (Nat.zero_le _),
        Nat.max_eq_right le]
    have ok := observe_send (m := installed) (e := y) hp
    unfold SendOk at ok
    rcases ok vR with (⟨hpR, sbR⟩ | termR) | ⟨full, zeroR, sR, hsR, sessR⟩
    · refine .inr ⟨fs, bounded, fun ns => (ns ⟨f, nx, by rw [mon_snoc]; exact hpR⟩).elim, fun f' nx' hp' => ?_,
        sealedY⟩
      rw [mon_snoc] at hp' ⊢
      rw [hpR] at hp'
      cases hp'
      rw [sbR]
      exact ⟨lim, rawB⟩
    · exact .inl (by rw [mon_snoc]; exact termR)
    · refine track_boundary (fs := fs ++ [f]) ?_ ?_ (fun _ => by rw [mon_snoc]; exact zeroR) ?_
      · intro f' mem
        rcases List.mem_append.mp mem with old | new
        · exact bounded f' old
        · rw [List.mem_singleton.mp new]; exact sending_fits inv hp
      · rw [rawB, full, ByteArray.extract_zero_size, stream_snoc]
      · intro f' mem k
        rcases List.mem_append.mp mem with old | new
        · exact sealedY f' old k
        · obtain rfl := List.mem_singleton.mp new
          have prov := Pid1Entries.Reply.prov_monAt g
          rw [hp] at prov
          rw [mon_snoc]
          show ReadyPost.Past (observe installed (monAt installed g) y).session.phase
          rw [sessR]
          exact ReadyPost.past_sent hsR prov k
  · have zeroA : (monAt installed g).sentBytes = 0 :=
      FrameIdle.idle_monAt installed g snd (by simpa using termA)
    have none : FrameRawLive.counted installed y = .empty := by
      rw [counted_def]
      by_cases peer : peerOf installed y = some (3,5000)
      · rw [ite_eq_left peer]
        rw [ps, peer] at vB
        have nil := scan_idle _ _ snd vB
        exact (congrArg joinPackets nil : _)
      · rw [ite_eq_right peer]
    refine track_boundary (fs := fs) bounded ?_ (fun _ => ?_) sealedY
    · rw [raw, none, ByteArray.append_empty]; exact idle snd
    · rw [mon_snoc]; exact FrameIdle.zero_entry y snd zeroA

/-- At a frame CALL: the track holds at every prefix from which the session sends throughout. -/
theorem frame_track {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (on : Control.selected u) (target : u.RIP.toNat ∈ ReleasePC.frameWrites)
    {g post} (split : h = g ++ post)
    (sending : ∀ a b, post = a ++ b → Sends (monAt installed (g ++ a)).session.phase) :
    Track g := by
  obtain ⟨pre, e, tail, hsplit, -, -, -, raw0, attest, step⟩ := FrameRawLive.raw_tail inv src sel run on target
  have notAttest : ¬ Sends (monAt installed pre).session.phase := by
    rw [attest]; rintro ⟨_, _, eq⟩; cases eq
  -- `g` reaches past the ingress edge: every prefix from `g` on sends, and the ingress is `.attest`.
  obtain ⟨a, rfl, rest⟩ : ∃ a, g = pre ++ e :: a ∧ tail = a ++ post := by
    rcases List.append_eq_append_iff.mp (split.symm.trans hsplit) with ⟨a', hpre, hpost⟩ | ⟨c', hg, htail⟩
    · exact (notAttest (hpre ▸ sending a' (e :: tail) hpost)).elim
    · cases c' with
      | nil =>
        have := sending [] post (by simp)
        rw [hg] at this
        simp at this
        exact (notAttest this).elim
      | cons e' a =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj htail
        exact ⟨a, hg, rfl⟩
  -- The track along the tail.
  have base : Track (pre ++ [e]) := by
    have zeroPre : (monAt installed pre).sentBytes = 0 :=
      FrameIdle.idle_monAt installed pre notAttest (by rw [attest]; rfl)
    refine track_boundary (fs := []) (by simp) (by rw [raw0]; rfl) (fun _ => ?_) (by simp)
    rw [mon_snoc]
    exact FrameIdle.zero_entry e notAttest zeroPre
  have walk : ∀ n (a : List Edge) b, a.length = n → tail = a ++ b → Track (pre ++ e :: a) := by
    intro n
    induction n with
    | zero =>
      intro a b len _
      rw [List.length_eq_zero_iff.mp len]
      exact base
    | succ n ih =>
      intro a b len eq
      have ne : a ≠ [] := by rintro rfl; simp at len
      obtain ⟨a', y, rfl⟩ : ∃ a' y, a = a' ++ [y] := ⟨a.dropLast, a.getLast ne, (List.dropLast_concat_getLast ne).symm⟩
      have len' : a'.length = n := by simpa using len
      have eq' : tail = a' ++ y :: b := by simpa using eq
      have prev := ih a' (y :: b) len' eq'
      have assoc : pre ++ e :: (a' ++ [y]) = (pre ++ e :: a') ++ [y] := by simp
      rw [assoc]
      have hy : h = (pre ++ e :: a') ++ y :: b := by rw [hsplit, eq']; simp
      obtain ⟨wg, invg⟩ := inv.prefix (pre ++ e :: a').length y (by rw [hy]; simp)
      have take : h.take (pre ++ e :: a').length = pre ++ e :: a' := by rw [hy, List.take_left]
      rw [take] at invg
      have valid : (monAt installed ((pre ++ e :: a') ++ [y])).valid = true :=
        Contracts.Reply.valid_prefix (suffix := b) (by
          have mon := inv.endpoint.monitor
          rw [hy] at mon
          simpa using mon)
      exact track_step invg valid (step a' y b eq' valid) prev
  exact walk a.length a post rfl rest

/-- At a frame CALL: the session stream ends on a record boundary at every prefix that starts a
send with no byte counted, provided the session sends from there on. -/
theorem frame_boundary {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (on : Control.selected u) (target : u.RIP.toNat ∈ ReleasePC.frameWrites)
    {g post} (split : h = g ++ post)
    (sending : ∀ a b, post = a ++ b → Sends (monAt installed (g ++ a)).session.phase)
    (zero : (monAt installed g).sentBytes = 0) :
    (rawAt installed g).size = encodedLength (framesAt installed g) := by
  have track := frame_track inv src sel run on target split sending
  obtain ⟨f, nx, hp⟩ := sending [] post (by simp)
  simp only [List.append_nil] at hp
  rcases track with term | ⟨fs, bounded, -, send, -⟩
  · rw [hp] at term; simp [isTerminalPhase] at term
  obtain ⟨-, raw⟩ := send f nx hp
  rw [zero, ByteArray.extract_same, ByteArray.append_empty] at raw
  show (rawAt installed _).size = encodedLength (records (rawAt installed _))
  rw [raw, records_stream fs bounded, stream_size]

/-- At a frame CALL with no byte counted: a READY or reply frame among the complete frames puts
the session past READY. -/
theorem frame_sealed {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (on : Control.selected u) (target : u.RIP.toNat ∈ ReleasePC.frameWrites)
    {f nx} (phase : (monAt installed h).session.phase = .sending f nx)
    (zero : (monAt installed h).sentBytes = 0) :
    ∀ g ∈ framesAt installed h, SealedKind g → ReadyPost.Past (monAt installed h).session.phase := by
  have track := frame_track inv src sel run on target (g := h) (post := []) (by simp)
    (fun a b eq => by
      obtain rfl : a = [] := (List.append_eq_nil_iff.mp eq.symm).1
      rw [List.append_nil, phase]
      exact ⟨f, nx, rfl⟩)
  rcases track with term | ⟨fs, bounded, -, send, sealed⟩
  · rw [phase] at term; simp [isTerminalPhase] at term
  obtain ⟨-, raw⟩ := send f nx phase
  rw [zero, ByteArray.extract_same, ByteArray.append_empty] at raw
  have frames : framesAt installed h = fs := by
    show records (rawAt installed h) = fs
    rw [raw, records_stream fs bounded]
  rw [frames]
  exact sealed

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.FrameTrack
