import ProvableZdr.Gate.Proof.Invariant
import ProvableZdr.Gate.Contracts.Reply.SessionEarly
import ProvableZdr.Gate.Contracts.Reply.ObserveShape
import ProvableZdr.Gate.Contracts.Attempt.Monitor

/-! # The reply counter is the session index

`ReplyIndex m h w`: the cursor's counter `w.next` is the index of the request the session serves
(one behind while a reply frame is sent but not yet reserved), and READY has been reserved in
every serving phase. It is the planned last field of `Invariant`; this file proves its step.

`replyIndex_step` takes the edge's `WireDelta`, the new ledger, and `SendSync` (the wire step and
the session agree on the frame being sent), with two facts about the session alone:
* `Prov`: the frame of a `.sending` or `.waitingToReply` phase is what the session sealed there
  (FAIL, the attestation document, READY, or the sealed reply of request `i` before `.ready (i+1)`).
  It holds for every session the reference steps reach (`prov_fold`), so for every monitor
  (`prov_monAt`).
* the edge's session inputs are `Shaped` (`observe_shape`): NSM replies, then at most one call
  input, or FATAL and one more.

`replyIndex_step_installed` discharges both for the installed model. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.Reply
open Spec Spec.Gate
open ProvableZdr.Gate.Contracts.Attempt (advance_def pause_def emit_def sendFrame_def reading_def
  sealBeforeSleep_def noChild_def sealRep_kind step_fatal_phase)
open ProvableZdr.Gate.Contracts.Reply (dispatch_attest dispatch_load dispatch_weights dispatch_ready
  step_cases session_done_step rejectLoad_eqn cls Shaped observe_shape)

set_option quotPrecheck false
local notation "Adv" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Dispatch" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.dispatch
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading

/-! ### Statements (the shapes of `docs/gate/record-batch/ReplySync.lean`) -/

/-- The three terminal phases. -/
def cleanup : Phase → Prop
  | .truncating | .retryTruncate | .paused => True
  | _ => False

/-- The wire step and the session agree on the frame being sent. -/
structure SendSync (m : Model) (h : List Edge) (w : Cursor) (e : Edge) (v : Cursor) : Prop where
  /-- A frame enters the plan only while the session is sending that frame. -/
  reserved : ∀ f, planned m (h ++ [e]) v = planned m h w ++ [f] →
    ∃ next, (monAt m h).session.phase = .sending f next
  /-- When the session leaves a send for anything but cleanup, its frame is in the plan. -/
  finished : ∀ f next, (monAt m h).session.phase = .sending f next →
    (monAt m (h ++ [e])).session.phase ≠ .sending f next →
    ¬ cleanup (monAt m (h ++ [e])).session.phase → f ∈ planned m (h ++ [e]) v

/-! ### The phase-level index -/

/-- `ReplyIndex` of a phase and a cursor's two fields. -/
def Idx (p : Phase) (r : Bool) (n : Nat) : Prop :=
  (∀ i, phaseIndex p = some i → n = i ∨ ∃ f nx, p = .sending f nx ∧ f.kind = 0x82 ∧ n + 1 = i) ∧
  (serving p ∨ (∃ f nx, p = .sending f nx ∧ serving nx ∧ f.kind ≠ 0x85) → r = true)

theorem ReplyIndex.idx {m h w} (index : ReplyIndex m h w) :
    Idx (monAt m h).session.phase w.ready w.next :=
  ⟨index.next, index.ready⟩

theorem ReplyIndex.of_idx {m h w} (idx : Idx (monAt m h).session.phase w.ready w.next) :
    ReplyIndex m h w :=
  ⟨idx.1, idx.2⟩

/-! ### What the session sealed -/

/-- The phases a FAIL frame returns to: the reading phase it was sent from, or the pause. -/
def FailNext : Phase → Prop
  | .attest | .load .. | .weights .. | .ready .. | .paused => True
  | _ => False

/-- The frames a session sends, and the phase each send returns to. -/
def SendProv (f : Frame) (nx : Phase) : Prop :=
  (f = fail ∧ FailNext nx) ∨ (f.kind = 0x81 ∧ ∃ sk, nx = .load sk) ∨
  (∃ keys, sealReady keys = some f ∧ nx = .ready keys 0) ∨
  (∃ keys i plain, sealRep keys i plain = some f ∧
    nx = (if i+1 == 2^64 then .paused else .ready keys (i+1)))

/-- The frame of a reply wait or of a send is what the session sealed. -/
def Prov : Phase → Prop
  | .waitingToReply keys i _ f => ∃ plain, sealRep keys i plain = some f
  | .sending f nx => SendProv f nx
  | _ => True

theorem sealReady_kind {k : Keys} {f : Frame} (h : sealReady k = some f) : f.kind = 0x85 := by
  change (Hpke.gcmSeal k.rep readyNonce readyAAD "READY".toUTF8).bind
    (fun ct => some ⟨0x85, ct⟩) = some f at h
  cases hseal : Hpke.gcmSeal k.rep readyNonce readyAAD "READY".toUTF8 <;>
    simp only [hseal, Option.bind_none, Option.bind_some, reduceCtorEq, Option.some.injEq] at h
  subst f
  rfl

theorem fail_kind : fail.kind = 0x84 := rfl

theorem SendProv.next_prov {f nx} (prov : SendProv f nx) : Prov nx := by
  rcases prov with ⟨_, fn⟩ | ⟨_, sk, rfl⟩ | ⟨keys, _, rfl⟩ | ⟨keys, i, plain, _, rfl⟩
  · cases nx <;> first | trivial | exact fn.elim
  · trivial
  · trivial
  · split <;> trivial

theorem SendProv.not_sending {f nx} (prov : SendProv f nx) : ∀ g nx', nx ≠ .sending g nx' := by
  intro g nx' eq
  subst eq
  rcases prov with ⟨_, fn⟩ | ⟨_, sk, eq⟩ | ⟨keys, _, eq⟩ | ⟨keys, i, plain, _, eq⟩
  · exact fn
  · cases eq
  · cases eq
  · split at eq <;> cases eq

/-! ### Leaves of the index -/

theorem idx_term {p : Phase} {r n} (ix : phaseIndex p = none) (ns : ¬ serving p)
    (nsend : ∀ f nx, p ≠ .sending f nx) : Idx p r n := by
  refine ⟨fun i h => ?_, fun h => ?_⟩
  · rw [ix] at h
    cases h
  · rcases h with sv | ⟨f, nx, eq, _⟩
    · exact (ns sv).elim
    · exact (nsend f nx eq).elim

theorem idx_truncating {r n} : Idx .truncating r n := idx_term rfl id nofun
theorem idx_retry {r n} : Idx .retryTruncate r n := idx_term rfl id nofun
theorem idx_paused {r n} : Idx .paused r n := idx_term rfl id nofun

theorem idx_cleanup {p : Phase} {r n} (c : cleanup p) : Idx p r n := by
  cases p <;> first | exact idx_truncating | exact idx_retry | exact idx_paused | exact c.elim

/-- A send that returns to a phase with no index. -/
theorem idx_sendTerm {f : Frame} {nx : Phase} {r n} (ix : phaseIndex nx = none) (ns : ¬ serving nx) :
    Idx (.sending f nx) r n := by
  refine ⟨fun i h => ?_, fun h => ?_⟩
  · change phaseIndex nx = some i at h
    rw [ix] at h
    cases h
  · rcases h with sv | ⟨g, nx', eq, sv, _⟩
    · exact sv.elim
    · cases eq
      exact (ns sv).elim

/-- A move between two phases that send nothing, keeping or entering the index. -/
theorem idx_move {p q : Phase} {r n} (old : Idx p r n) (pns : ∀ f nx, p ≠ .sending f nx)
    (qns : ∀ f nx, q ≠ .sending f nx) (ix : ∀ i, phaseIndex q = some i → phaseIndex p = some i)
    (sv : serving q → serving p) : Idx q r n := by
  refine ⟨fun i h => ?_, fun h => ?_⟩
  · rcases old.1 i (ix i h) with eq | ⟨f, nx, eq, _⟩
    · exact .inl eq
    · exact (pns f nx eq).elim
  · rcases h with s | ⟨f, nx, eq, _⟩
    · exact old.2 (.inl (sv s))
    · exact (qns f nx eq).elim

/-- Entering the send of a frame that is not a reply. -/
theorem idx_toSend {p nx : Phase} {f : Frame} {r n} (old : Idx p r n)
    (pns : ∀ f nx, p ≠ .sending f nx) (ix : ∀ i, phaseIndex nx = some i → phaseIndex p = some i)
    (kind : f.kind ≠ 0x82) (rd : serving nx → f.kind ≠ 0x85 → r = true) :
    Idx (.sending f nx) r n := by
  refine ⟨fun i h => ?_, fun h => ?_⟩
  · rcases old.1 i (ix i h) with eq | ⟨g, nx', eq, _⟩
    · exact .inl eq
    · exact (pns g nx' eq).elim
  · rcases h with s | ⟨g, nx', eq, sv, k⟩
    · exact s.elim
    · cases eq
      exact rd sv k

/-- Entering the send of the sealed reply of request `i`, before READY of request `i + 1`. -/
theorem idx_reply {keys i y f r n} (old : Idx (.waitingToReply keys i y f) r n)
    (kind : f.kind = 0x82) : Idx (.sending f (.ready keys (i+1))) r n := by
  have hn : n = i := by
    rcases old.1 i rfl with eq | ⟨_, _, eq, _⟩
    · exact eq
    · cases eq
  have hr : r = true := old.2 (.inl trivial)
  refine ⟨fun j h => .inr ⟨f, _, rfl, kind, ?_⟩, fun _ => hr⟩
  cases h
  omega

/-- What a finished send needs: a sealed reply of request `i` puts the counter past `i`, and READY
makes the cursor ready. -/
def Sent (r : Bool) (n : Nat) (f : Frame) : Prop :=
  (∀ keys i plain, sealRep keys i plain = some f → i < n) ∧
    (∀ keys, sealReady keys = some f → r = true)

theorem Sent.quiet {r n} {f : Frame} (k2 : f.kind ≠ 0x82) (k5 : f.kind ≠ 0x85) : Sent r n f :=
  ⟨fun _ _ _ h => (k2 (sealRep_kind h)).elim, fun _ h => (k5 (sealReady_kind h)).elim⟩

/-- Leaving a send for the phase it returns to. -/
theorem idx_sent {f nx r n} (old : Idx (.sending f nx) r n) (prov : SendProv f nx)
    (sent : Sent r n f) : Idx nx r n := by
  rcases prov with ⟨rfl, fn⟩ | ⟨k, sk, rfl⟩ | ⟨keys, hs, rfl⟩ | ⟨keys, i, plain, hs, rfl⟩
  · refine ⟨fun i h => ?_, fun h => ?_⟩
    · rcases old.1 i h with eq | ⟨g, nx', eq, k, _⟩
      · exact .inl eq
      · cases eq
        exact absurd k (by decide)
    · rcases h with sv | ⟨g, nx', eq, _⟩
      · exact old.2 (.inr ⟨fail, nx, rfl, sv, by decide⟩)
      · subst eq
        exact fn.elim
  · refine ⟨fun i h => ?_, fun h => ?_⟩
    · cases h
      rcases old.1 0 rfl with eq | ⟨_, _, _, _, eq⟩
      · exact .inl eq
      · omega
    · rcases h with sv | ⟨_, _, eq, _⟩
      · exact sv.elim
      · cases eq
  · refine ⟨fun i h => ?_, fun _ => sent.2 keys hs⟩
    cases h
    rcases old.1 0 rfl with eq | ⟨_, _, _, _, eq⟩
    · exact .inl eq
    · omega
  · have lt := sent.1 keys i plain hs
    have kind := sealRep_kind hs
    cases hc : (i+1 == 2^64) with
    | true =>
      simp only [hc, ↓reduceIte] at old ⊢
      exact idx_paused
    | false =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at old ⊢
      refine ⟨fun j h => ?_, fun _ => old.2 (.inr ⟨f, _, rfl, trivial, by rw [kind]; decide⟩)⟩
      cases h
      rcases old.1 (i+1) rfl with eq | ⟨_, _, _, _, eq⟩
      · exact .inl eq
      · omega

/-! ### One step of the reference session -/

/-- The kinds of frames that need no ledger fact when their send finishes. -/
def Quiet (f : Frame) : Prop := f.kind ≠ 0x82 ∧ f.kind ≠ 0x85

theorem fail_quiet : Quiet fail := ⟨by decide, by decide⟩

theorem doc_quiet (doc : ByteArray) : Quiet ⟨0x81, doc⟩ :=
  ⟨fun h => absurd (show (0x81 : UInt8) = 0x82 from h) (by decide),
   fun h => absurd (show (0x81 : UInt8) = 0x85 from h) (by decide)⟩

open Lean Meta Elab Tactic in
/-- Run `cases` on every equation between `Phase` or `Input` constructor applications. -/
elab "reply_phase_eqs" : tactic => do
  let rec go (fuel : Nat) : TacticM Unit := do
    match fuel with
    | 0 => return
    | fuel + 1 =>
      let g ← getMainGoal
      let found ← g.withContext do
        for d in (← getLCtx) do
          if d.isImplementationDetail then continue
          let ty ← instantiateMVars d.type
          let some (α, l, r) := ty.eq? | continue
          unless α.isConstOf ``ProvableZdr.Spec.Gate.Phase || α.isConstOf ``ProvableZdr.Spec.Gate.Input do continue
          unless (← isConstructorApp l) && (← isConstructorApp r) do continue
          let saved ← saveState
          try
            let subgoals ← g.cases d.fvarId
            match subgoals.toList with
            | [] => replaceMainGoal []; return some true
            | [sg] => replaceMainGoal [sg.mvarId]; return some false
            | _ => saved.restore
          catch _ => saved.restore
        return none
      match found with
      | some true => return
      | some false => go fuel
      | none => return
  go 64

macro "prov_leaf" : tactic => `(tactic| first
  | exact True.intro
  | assumption
  | exact SendProv.next_prov ‹_›
  | exact Or.inl ⟨rfl, True.intro⟩
  | exact Or.inr (Or.inl ⟨rfl, _, rfl⟩)
  | exact Or.inr (Or.inr (Or.inl ⟨_, ‹_›, rfl⟩))
  | exact ⟨_, ‹_›⟩
  | (obtain ⟨plain, hs⟩ := ‹∃ plain, sealRep _ _ plain = some _›
     exact Or.inr (Or.inr (Or.inr ⟨_, _, plain, hs, rfl⟩)))
  | (obtain ⟨plain, hs⟩ := ‹∃ plain, sealRep _ _ plain = some _›
     exact Or.inr (Or.inr (Or.inr ⟨_, _, plain, hs, by split <;> first | rfl | contradiction⟩))))

set_option maxHeartbeats 4000000 in
theorem adv_prov {s : Session} {input : Input} (old : Prov s.phase) : Prov (Adv s input).phase := by
  revert old
  rw [advance_def]
  cases hp : s.phase <;> cases input <;> intro old <;>
    simp only [pause_def, emit_def, sendFrame_def, sealBeforeSleep_def, noChild_def,
      rejectLoad_eqn, hp]
  all_goals (repeat' split)
  all_goals (try rw [hp])
  all_goals (try reply_phase_eqs)
  all_goals (try simp only [hp] at old)
  all_goals prov_leaf

theorem dispatch_prov {t : Session} (rd : Reading t.phase = true) (f : Frame) :
    Prov (Dispatch t f).phase := by
  cases hp : t.phase with
  | attest => rw [dispatch_attest hp]; split <;> prov_leaf
  | load sk => rw [dispatch_load hp]; split <;> (try split) <;> prov_leaf
  | weights kw keys j => rw [dispatch_weights hp]; split <;> (try split) <;> prov_leaf
  | ready keys i => rw [dispatch_ready hp]; split <;> (try split) <;> (try split) <;> prov_leaf
  | _ => rw [hp] at rd; simp [reading_def] at rd

theorem prov_step {s : Session} {input : Input} (old : Prov s.phase) :
    Prov (step s input).phase := by
  rcases step_cases s input with e | e | ⟨f, rest, rd, e⟩
  · rw [e]; exact adv_prov old
  · rw [e]; trivial
  · rw [e]; exact dispatch_prov (t := {Adv s input with pending := rest}) rd f

theorem prov_fold (ins : List Input) {s : Session} (old : Prov s.phase) :
    Prov (ins.foldl step s).phase := by
  induction ins generalizing s with
  | nil => exact old
  | cons i rest ih => exact ih (prov_step old)

/-! ### The index through one step -/

set_option hygiene false in
/-- Side goals of the index leaves: not a send, the index transfers, serving transfers, kinds. -/
macro "idx_side" : tactic => `(tactic| first
  | (intro _ _ h; cases h; done)
  | (intro _ h; exact h)
  | (intro _ h; cases h; done)
  | (intro _; exact True.intro)
  | (intro h; exact False.elim h)
  | decide
  | exact (doc_quiet _).1
  | (rw [sealReady_kind ‹_›]; decide)
  | (intro _ _; exact old.2 (Or.inl True.intro))
  | (intro _ k; exact absurd (sealReady_kind ‹_›) k))

set_option hygiene false in
macro "idx_leaf" : tactic => `(tactic| first
  | exact old
  | exact idx_truncating
  | exact idx_retry
  | exact idx_paused
  | (refine idx_sendTerm ?_ ?_ <;> first | rfl | (intro h; exact False.elim h))
  | (refine idx_move old ?_ ?_ ?_ ?_ <;> idx_side)
  | (refine idx_toSend old ?_ ?_ ?_ ?_ <;> idx_side)
  | (obtain ⟨_, hs⟩ := prov
     exact idx_reply old (sealRep_kind hs))
  | exact idx_sent old prov (sent _ _ rfl rfl)
  | exact idx_sent old prov (sent _ _ rfl True.intro))

set_option maxHeartbeats 4000000 in
theorem adv_idx {s : Session} {input : Input} {r n} (prov : Prov s.phase) (old : Idx s.phase r n)
    (sent : ∀ f nx, s.phase = .sending f nx → input = .sent true → Sent r n f) :
    Idx (Adv s input).phase r n := by
  revert prov old sent
  rw [advance_def]
  cases hp : s.phase <;> cases input <;> intro prov old sent <;>
    simp only [pause_def, emit_def, sendFrame_def, sealBeforeSleep_def, noChild_def,
      rejectLoad_eqn, hp]
  all_goals (repeat' split)
  all_goals (try rw [hp])
  all_goals (try reply_phase_eqs)
  all_goals (try simp only [hp] at old prov sent)
  all_goals (try idx_leaf)

theorem dispatch_idx {t : Session} {r n} (rd : Reading t.phase = true) (old : Idx t.phase r n)
    (f : Frame) : Idx (Dispatch t f).phase r n := by
  revert old
  cases hp : t.phase with
  | attest => intro old; rw [dispatch_attest hp]; split <;> idx_leaf
  | load sk => intro old; rw [dispatch_load hp]; split <;> (try split) <;> idx_leaf
  | weights kw keys j => intro old; rw [dispatch_weights hp]; split <;> (try split) <;> idx_leaf
  | ready keys i =>
    intro old; rw [dispatch_ready hp]; split <;> (try split) <;> (try split) <;> idx_leaf
  | _ => rw [hp] at rd; simp [reading_def] at rd

theorem step_idx {s : Session} {input : Input} {r n} (prov : Prov s.phase) (old : Idx s.phase r n)
    (sent : ∀ f nx, s.phase = .sending f nx → input = .sent true → Sent r n f) :
    Idx (step s input).phase r n := by
  have a := adv_idx prov old sent
  rcases step_cases s input with e | e | ⟨f, rest, rd, e⟩
  · rw [e]; exact a
  · rw [e]; exact idx_truncating
  · rw [e]; exact dispatch_idx (t := {Adv s input with pending := rest}) rd a f

/-! ### Sends inside one edge -/

theorem dispatch_sending {t : Session} (rd : Reading t.phase = true) (f : Frame) {g nx}
    (e : (Dispatch t f).phase = .sending g nx) : g = fail := by
  cases hp : t.phase with
  | attest => rw [dispatch_attest hp] at e; split at e <;> cases e; rfl
  | load sk => rw [dispatch_load hp] at e; split at e <;> (try split at e) <;> cases e <;> rfl
  | weights kw keys j =>
    rw [dispatch_weights hp] at e; split at e <;> (try split at e) <;> cases e <;> rfl
  | ready keys i =>
    rw [dispatch_ready hp] at e
    split at e <;> (try split at e) <;> (try split at e) <;> cases e <;> rfl
  | _ => rw [hp] at rd; simp [reading_def] at rd

theorem adv_nsm {s : Session} {raw : ByteArray} :
    (Adv s (.nsm raw)).phase = s.phase ∨
      (∃ doc sk, (Adv s (.nsm raw)).phase = .sending ⟨0x81, doc⟩ (.load sk)) ∨
      (Adv s (.nsm raw)).phase = .truncating := by
  rw [advance_def]
  cases hp : s.phase <;> simp only [pause_def, emit_def, sendFrame_def, hp]
  all_goals (repeat' split)
  all_goals (try reply_phase_eqs)
  all_goals first
    | exact Or.inl rfl
    | exact Or.inl True.intro
    | exact True.intro
    | exact Or.inl hp.symm
    | exact Or.inr (Or.inr rfl)
    | exact Or.inr (Or.inr True.intro)
    | exact Or.inr (Or.inl ⟨_, _, rfl⟩)

theorem nsm_step_sending {s : Session} {raw : ByteArray} {g nx}
    (e : (step s (.nsm raw)).phase = .sending g nx) : s.phase = .sending g nx ∨ Quiet g := by
  rcases step_cases s (.nsm raw) with e' | e' | ⟨f, rest, rd, e'⟩
  · rw [e'] at e
    rcases adv_nsm (s := s) (raw := raw) with a | ⟨doc, sk, a⟩ | a
    · exact .inl (a ▸ e)
    · rw [a] at e
      cases e
      exact .inr (doc_quiet doc)
    · rw [a] at e
      cases e
  · rw [e'] at e
    cases e
  · rw [e'] at e
    exact .inr (dispatch_sending (t := {Adv s (.nsm raw) with pending := rest}) rd f e ▸ fail_quiet)

theorem adv_sent_true {s : Session} {f nx} (hp : s.phase = .sending f nx) :
    (Adv s (.sent true)).phase = nx ∨ (Adv s (.sent true)).phase = .truncating := by
  rw [advance_def, hp]
  simp only [pause_def, emit_def]
  all_goals (repeat' split)
  all_goals (try reply_phase_eqs)
  all_goals first
    | exact .inl rfl
    | exact .inr rfl
    | (left; simp_all)

theorem sent_step_sending {s : Session} {g nx g' nx'} (hp : s.phase = .sending g nx)
    (prov : SendProv g nx) (e : (step s (.sent true)).phase = .sending g' nx') : g' = fail := by
  rcases step_cases s (.sent true) with e' | e' | ⟨f, rest, rd, e'⟩
  · rw [e'] at e
    rcases adv_sent_true (s := s) hp with a | a
    · rw [a] at e
      exact (prov.not_sending g' nx' e).elim
    · rw [a] at e
      cases e
  · rw [e'] at e
    cases e
  · rw [e'] at e
    exact dispatch_sending (t := {Adv s (.sent true) with pending := rest}) rd f e

theorem cleanup_adv {s : Session} {input : Input} (c : cleanup s.phase) :
    cleanup (Adv s input).phase := by
  rw [advance_def]
  cases hp : s.phase <;> rw [hp] at c <;> (try exact c.elim) <;> cases input <;>
    simp only [pause_def, emit_def, hp]
  all_goals (repeat' split)
  all_goals (try reply_phase_eqs)
  all_goals first | exact True.intro | (rw [hp]; exact True.intro)

theorem cleanup_reading {p : Phase} (c : cleanup p) : Reading p = false := by
  cases p <;> first | exact c.elim | rfl

theorem cleanup_step {s : Session} {input : Input} (c : cleanup s.phase) :
    cleanup (step s input).phase := by
  have a := cleanup_adv (input := input) c
  rcases step_cases s input with e | e | ⟨f, rest, rd, e⟩
  · rw [e]; exact a
  · rw [e]; exact True.intro
  · have := cleanup_reading a
    rw [this] at rd
    cases rd

theorem cleanup_fatal (s : Session) : cleanup (step s .fatal).phase := by
  rcases step_fatal_phase s with e | e | e <;> rw [e] <;> exact True.intro

/-- The NSM replies of an edge keep the index, and a send they reach is the edge's first one or
needs no ledger fact. -/
theorem nsm_fold (ns : List Input) (hns : ∀ i ∈ ns, ∃ raw, i = Input.nsm raw) {s : Session} {r n}
    (prov : Prov s.phase) (old : Idx s.phase r n) :
    Idx (ns.foldl step s).phase r n ∧
      ∀ g nx, (ns.foldl step s).phase = .sending g nx → s.phase = .sending g nx ∨ Quiet g := by
  induction ns generalizing s with
  | nil => exact ⟨old, fun _ _ e => .inl e⟩
  | cons i rest ih =>
    obtain ⟨raw, rfl⟩ := hns _ List.mem_cons_self
    have o1 := step_idx (input := .nsm raw) prov old (fun _ _ _ h => nomatch h)
    obtain ⟨idx, track⟩ := ih (fun i m => hns i (List.mem_cons_of_mem _ m)) (prov_step prov) o1
    refine ⟨idx, fun g nx e => ?_⟩
    rcases track g nx e with e1 | q
    · exact nsm_step_sending e1
    · exact .inr q

/-- One edge's session inputs keep the index, given the ledger fact for the send the edge
finishes. -/
theorem idx_edge {s : Session} {ins : List Input} (shaped : Shaped ins) {r n}
    (prov : Prov s.phase) (old : Idx s.phase r n)
    (sent : ∀ f nx, s.phase = .sending f nx → ¬ Quiet f →
      (ins.foldl step s).phase ≠ .sending f nx → ¬ cleanup (ins.foldl step s).phase → Sent r n f) :
    Idx (ins.foldl step s).phase r n := by
  obtain ⟨ns, cs, rfl, hns, hcs⟩ := shaped
  rw [List.foldl_append] at sent ⊢
  obtain ⟨i1, track⟩ := nsm_fold ns hns prov old
  have p1 := prov_fold ns prov
  generalize ns.foldl step s = t at i1 track p1 sent ⊢
  rcases hcs with len | ⟨c', rfl⟩
  · match cs, len with
    | [], _ => exact i1
    | [c], _ =>
      show Idx (step t c).phase r n
      by_cases cl : cleanup (step t c).phase
      · exact idx_cleanup cl
      · refine step_idx p1 i1 (fun g nx tg hc => ?_)
        subst hc
        by_cases q : Quiet g
        · exact Sent.quiet q.1 q.2
        · rcases track g nx tg with sg | q'
          · refine sent g nx sg q (fun eq => ?_) cl
            have pg : SendProv g nx := by rw [tg] at p1; exact p1
            have := sent_step_sending tg pg eq
            exact q (this ▸ fail_quiet)
          · exact (q q').elim
  · exact idx_cleanup (cleanup_step (cleanup_fatal t))

/-! ### The wire step -/

/-- Reserving the frame being sent moves the cursor to the index of the send. -/
theorem idx_reserve {p : Phase} {rx b i f c j} (old : Idx p b i) (prov : Prov p)
    (r : Reserve rx b i f c j) (at_ : ∃ nx, p = .sending f nx) : Idx p c j := by
  obtain ⟨nx, rfl⟩ := at_
  cases r with
  | fail => exact old
  | doc _ => exact old
  | ready _ _ => exact ⟨old.1, fun _ => rfl⟩
  | reply _ hseal =>
    have kind := sealRep_kind hseal
    rcases prov with ⟨rfl, _⟩ | ⟨k1, _⟩ | ⟨keys', hs, _⟩ | ⟨keys', n', plain', hs, rfl⟩
    · exact absurd kind (by decide)
    · rw [kind] at k1
      exact absurd k1 (by decide)
    · rw [sealReady_kind hs] at kind
      exact absurd kind (by decide)
    · obtain ⟨hi, _, w1⟩ := reply_wire hseal
      obtain ⟨hn, _, w2⟩ := reply_wire hs
      have eq := counter_nonce_inj hi hn (Option.some.inj (w1.symm.trans w2))
      subst eq
      cases hc : (i+1 == 2^64) with
      | true =>
        simp only [hc, ↓reduceIte]
        exact idx_sendTerm rfl id
      | false =>
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun j h => by cases h; exact .inl rfl, fun _ => rfl⟩

theorem ready_of_mem {ns ready i} {x : ByteArray} (s : NonceSchedule ns ready i) (mem : x ∈ ns) :
    ready = true := by
  cases s with
  | empty => simp at mem
  | ready => rfl
  | reply _ _ => rfl

/-- A frame in the plan has its ledger fact. -/
theorem Ledger.sent {rx fs ready next f} (l : Ledger rx fs ready next) (mem : f ∈ fs) :
    Sent ready next f := by
  refine ⟨fun keys n plain sealed => ?_, fun keys sealed => ?_⟩
  · obtain ⟨hn, _, wire⟩ := reply_wire sealed
    have used : nonce 0 n ∈ fs.filterMap sealNonce := List.mem_filterMap.mpr ⟨f, mem, wire⟩
    rcases l.budget.used _ used with eq | ⟨j, lt, hj, eq⟩
    · exact (ready_ne_counter n eq.symm).elim
    · exact counter_nonce_inj hn hj eq ▸ lt
  · exact ready_of_mem l.budget (List.mem_filterMap.mpr ⟨f, mem, ready_wire sealed⟩)

/-! ### Results -/

/-- The reply-index step over one edge. -/
theorem replyIndex_step {m h w e v} (index : ReplyIndex m h w)
    (prov : Prov (monAt m h).session.phase)
    (shape : ∃ ins, (monAt m (h ++ [e])).session = ins.foldl step (monAt m h).session ∧ Shaped ins)
    (ledger : Ledger (rxAt m (h ++ [e])) (planned m (h ++ [e]) v) v.ready v.next)
    (wire : WireDelta (rxAt m (h ++ [e])) (planned m h w) w (planned m (h ++ [e]) v) v)
    (sync : SendSync m h w e v) : ReplyIndex m (h ++ [e]) v := by
  have idx0 : Idx (monAt m h).session.phase v.ready v.next := by
    have old := index.idx
    generalize hnew : planned m (h ++ [e]) v = new at wire
    cases wire with
    | keep hr hn => rw [hr, hn]; exact old
    | send r => exact idx_reserve old prov r (sync.reserved _ hnew)
  obtain ⟨ins, eq, sh⟩ := shape
  apply ReplyIndex.of_idx
  rw [eq]
  refine idx_edge sh prov idx0 (fun f nx at_ _ ne cl => ?_)
  rw [← eq] at ne cl
  exact Ledger.sent ledger (sync.finished f nx at_ ne cl)

theorem monAt_snoc (m : Model) (h : List Edge) (e : Edge) :
    (monAt m (h ++ [e])).session = (observe m (monAt m h) e).session := by
  simp [monAt, monitor, List.foldl_append]

/-- Every monitor's session phase carries what it sealed. -/
theorem prov_monAt (h : List Edge) : Prov (monAt installed h).session.phase := by
  suffices all : ∀ (h : List Edge) (a : Monitor), Prov a.session.phase →
      Prov (h.foldl (fun a e => {(observe installed a e) with pos := a.pos + 1}) a).session.phase from
    all h {} True.intro
  intro h
  induction h with
  | nil => intro a pa; exact pa
  | cons e rest ih =>
    intro a pa
    apply ih
    obtain ⟨ins, eq, _⟩ := observe_shape a e
    show Prov (observe installed a e).session.phase
    rw [eq]
    exact prov_fold ins pa

/-- The reply-index step for the installed model. -/
theorem replyIndex_step_installed {h w e v} (index : ReplyIndex installed h w)
    (ledger : Ledger (rxAt installed (h ++ [e])) (planned installed (h ++ [e]) v) v.ready v.next)
    (wire : WireDelta (rxAt installed (h ++ [e])) (planned installed h w) w
      (planned installed (h ++ [e]) v) v)
    (sync : SendSync installed h w e v) : ReplyIndex installed (h ++ [e]) v := by
  obtain ⟨ins, eq, sh, _⟩ := observe_shape (monAt installed h) e
  exact replyIndex_step index (prov_monAt h) ⟨ins, (monAt_snoc installed h e).trans eq, sh⟩
    ledger wire sync

/-- At boot the counter is `0`, not ready, and the session attests. -/
theorem replyIndex_nil (m : Model) : ReplyIndex m [] {} := by
  apply ReplyIndex.of_idx
  refine ⟨fun i h => .inl ?_, fun h => ?_⟩
  · cases h
    rfl
  · rcases h with sv | ⟨_, _, eq, _⟩
    · exact sv.elim
    · cases eq

end ProvableZdr.Gate.Proof.Pid1Entries.Reply
