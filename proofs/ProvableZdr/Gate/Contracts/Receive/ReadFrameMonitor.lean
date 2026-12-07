import ProvableZdr.Gate.Contracts.Receive.LoadPremises
import ProvableZdr.Gate.Contracts.Wire.ObservedRead
import ProvableZdr.Gate.Contracts.Reply.LoadKey
import ProvableZdr.Gate.Proof.Files.MonitorObservation
import ProvableZdr.Gate.Proof.Files.ForkHistory
import ProvableZdr.Gate.Proof.Launch.AttemptMonitorHistory
import ProvableZdr.Gate.CryptoBridge.Interleaving

/-! # Pure monitor, cursor, and frame-dispatch lemmas for `readFrame`

Exports:
* `no_child_when_receiving`: at any reached `Invariant` state whose monitor phase is
  `Receiving` (`.attest`, `.load`, `.weights`, or `.ready`), `outstandingChild h = none`.
* `fileBytes_zero_when_receiving`: at any `Receiving` phase, `(monAt installed h).fileBytes = 0`.
* `cursor_zero_of_quiet_suffix`: across any suffix emitting no vsock output events,
  `w0.ready = false` forces `w.ready = false ∧ w.next = 0`.
* `loadKey_of_record`: from `RecordMemory` in `.load key` at `h0`, derives both `HistKey`
  agreement and the NSM document witness at any extension `h = h0 ++ tail`.
* `step_load_frame` / `step_weights_frame`: exact `Spec.Gate.step` reduction on a complete
  encoded LOAD (`tag = 4`, `size = 97`) or WEIGHTS (`tag = 3`, `size = chunkSize j + 16`) frame. -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open Contracts.Wire Contracts.Reply Contracts.Attempt CryptoBridge

local syntax "observationPrivate%" ident : term
local macro_rules
  | `(observationPrivate% $n:ident) => pure (Lean.mkIdent (Lean.mkPrivateNameCore
      `ProvableZdr.Spec.Gate.Observation (`ProvableZdr.Spec.Gate ++ n.getId)))
local syntax "unfold_observation " ident (Lean.Parser.Tactic.location)? : tactic
local macro_rules
  | `(tactic| unfold_observation $n:ident $[$loc]?) =>
    `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `ProvableZdr.Spec.Gate.Observation (`ProvableZdr.Spec.Gate ++ n.getId))) $[$loc]?)

local syntax "sessionPrivate%" ident : term
local macro_rules
  | `(sessionPrivate% $n:ident) => pure (Lean.mkIdent (Lean.mkPrivateNameCore
      `ProvableZdr.Spec.Gate.Session (`ProvableZdr.Spec.Gate ++ n.getId)))
local syntax "unfold_session " ident (Lean.Parser.Tactic.location)? : tactic
local macro_rules
  | `(tactic| unfold_session $n:ident $[$loc]?) =>
    `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `ProvableZdr.Spec.Gate.Session (`ProvableZdr.Spec.Gate ++ n.getId))) $[$loc]?)

/-! ### 1. Terminal phases and `fileBytes = 0` outside `.writing` -/

/-- Terminal session phases (disjoint from `Receiving`, closed under every `step` input). -/
def TerminalPhase : Phase → Prop
  | .truncating | .retryTruncate | .paused => True
  | .sending _ next => TerminalPhase next
  | _ => False

theorem terminal_not_receiving {p : Phase} (t : TerminalPhase p) (r : Receiving p) : False := by
  cases r <;> cases t

private theorem terminal_drain {fuel : Nat} {s : Session} (t : TerminalPhase s.phase) :
    TerminalPhase ((sessionPrivate% drain) fuel s).phase := by
  cases fuel with
  | zero => exact t
  | succ k =>
    unfold_session drain
    have hnr : (sessionPrivate% reading) s.phase = false := by
      cases hp : s.phase <;> rw [hp] at t <;> first | rfl | exact t.elim
    simp only [Id.run, pure, hnr, Bool.not_false, Bool.true_or, ↓reduceIte]
    exact t

private theorem drain_nonreading (fuel : Nat) (s : Session)
    (hnr : (sessionPrivate% reading) s.phase = false) :
    ((sessionPrivate% drain) fuel s).phase = s.phase := by
  cases fuel with
  | zero => rfl
  | succ k => unfold_session drain; simp [Id.run, pure, hnr]

private theorem terminal_advance {s : Session} (t : TerminalPhase s.phase) (inp : Input) :
    TerminalPhase ((sessionPrivate% advance) s inp).phase := by
  unfold_session advance
  cases hp : s.phase <;> rw [hp] at t
  · exact t.elim
  · exact t.elim
  · exact t.elim
  · exact t.elim
  · exact t.elim
  · exact t.elim
  · exact t.elim
  · exact t.elim
  · exact t.elim
  · exact t.elim
  · exact t.elim
  · exact t.elim
  · exact t.elim
  · rename_i f next
    cases inp with
    | sent ok =>
      cases ok
      · unfold_session pause; trivial
      · dsimp only
        cases next <;> simp only [TerminalPhase] at t ⊢
        all_goals try exact t
        all_goals try (unfold_session pause; trivial)
    | clockError | waitError | eof | fatal => unfold_session pause; trivial
    | wire _ => exact t
    | _ => simp only [hp]; exact t
  · cases inp with
    | truncateResult res =>
      cases res <;> (unfold_session emit; try unfold_session emit; trivial)
    | _ => simp only [hp]; exact t
  · cases inp with
    | retryWake => unfold_session emit; trivial
    | _ => simp only [hp]; exact t
  · simp only [hp]; exact t

theorem terminal_step {s : Session} (t : TerminalPhase s.phase) (inp : Input) :
    TerminalPhase (Spec.Gate.step s inp).phase :=
  terminal_drain (terminal_advance t inp)

private theorem feed_session_eq (a : Monitor) (inp : Input) :
    ((observationPrivate% feed) a inp).session = Spec.Gate.step a.session inp := by
  unfold_observation feed
  dsimp only [Id.run, pure, bind]
  repeat' first
    | rfl
    | (unfold_observation modifyAttempt; split <;> rfl)
    | split

private theorem feed_fileBytes_eq (a : Monitor) (inp : Input) :
    ((observationPrivate% feed) a inp).fileBytes = a.fileBytes := by
  unfold_observation feed
  dsimp only [Id.run, pure, bind]
  repeat' first
    | rfl
    | (unfold_observation modifyAttempt; split <;> rfl)
    | split

private theorem modify_fileBytes_eq (a : Monitor) (f : Attempt → Attempt) :
    ((observationPrivate% modifyAttempt) a f).fileBytes = a.fileBytes := by
  unfold_observation modifyAttempt; split <;> rfl

private theorem modify_session_eq (a : Monitor) (f : Attempt → Attempt) :
    ((observationPrivate% modifyAttempt) a f).session = a.session := by
  unfold_observation modifyAttempt; split <;> rfl

private theorem accept_fileBytes_eq (a : Monitor) (bs : ByteArray) :
    (acceptBytes a bs).fileBytes = a.fileBytes := by
  unfold acceptBytes
  dsimp only [Id.run, pure, bind]
  repeat' first | rfl | rw [modify_fileBytes_eq] | split

private structure FileBytesInv (m : Monitor) : Prop where
  zero : (∀ kw keys j, m.session.phase ≠ .writing kw keys j) →
    ¬ TerminalPhase m.session.phase → m.fileBytes = 0

private theorem writing_step_nonfile {s : Session} {kw keys j}
    (hph : s.phase = .writing kw keys j) (inp : Input) (hne : inp ≠ .fileResult true) :
    (∃ kw' keys' j', (Spec.Gate.step s inp).phase = .writing kw' keys' j') ∨
      TerminalPhase (Spec.Gate.step s inp).phase := by
  rcases s with ⟨lm, ph, pend, acts⟩
  dsimp only at hph; subst hph
  have hAdv : (∃ kw' keys' j', ((sessionPrivate% advance) ⟨lm, .writing kw keys j, pend, acts⟩ inp).phase = .writing kw' keys' j') ∨
      TerminalPhase ((sessionPrivate% advance) ⟨lm, .writing kw keys j, pend, acts⟩ inp).phase := by
    unfold_session advance
    cases inp with
    | fileResult ok =>
      cases ok
      · exact .inr (by unfold_session rejectLoad; unfold_session sendFrame; unfold_session emit; trivial)
      · exact (hne rfl).elim
    | clockError | waitError | eof | fatal =>
      exact .inr (by unfold_session pause; trivial)
    | _ => exact .inl ⟨kw, keys, j, rfl⟩
  unfold Spec.Gate.step
  dsimp only
  rcases hAdv with ⟨kw', keys', j', h1⟩ | h2
  · exact .inl ⟨kw', keys', j', (drain_nonreading _ _ (by rw [h1]; rfl)).trans h1⟩
  · exact .inr (terminal_drain h2)

private def NotFileOk : Input → Prop
  | .fileResult true => False
  | _ => True

private theorem fileBytesInv_feed {a : Monitor} (old : FileBytesInv a) (inp : Input)
    (hne : NotFileOk inp) :
    FileBytesInv ((observationPrivate% feed) a inp) := ⟨by
  have hne' : inp ≠ .fileResult true := fun h => by subst h; exact hne
  intro hnw hnt
  rw [feed_fileBytes_eq]
  rw [feed_session_eq] at hnw hnt
  by_cases hw : ∃ kw keys j, a.session.phase = .writing kw keys j
  · obtain ⟨kw, keys, j, hph⟩ := hw
    rcases writing_step_nonfile hph inp hne' with ⟨kw', keys', j', h1⟩ | h2
    · exact (hnw kw' keys' j' h1).elim
    · exact (hnt h2).elim
  · by_cases ht : TerminalPhase a.session.phase
    · exact (hnt (terminal_step ht inp)).elim
    · exact old.zero (fun kw keys j h => hw ⟨kw, keys, j, h⟩) ht⟩

private theorem fileBytesInv_modify {a : Monitor} (old : FileBytesInv a) (f : Attempt → Attempt) :
    FileBytesInv ((observationPrivate% modifyAttempt) a f) :=
  ⟨by rw [modify_session_eq, modify_fileBytes_eq]; exact old.zero⟩

private theorem fileBytesInv_accept {a : Monitor} (old : FileBytesInv a) (bs : ByteArray) :
    FileBytesInv (acceptBytes a bs) :=
  ⟨by rw [Files.accept_session, accept_fileBytes_eq]; exact old.zero⟩

private theorem fileBytesInv_of_same {a b : Monitor} (old : FileBytesInv a)
    (hs : b.session = a.session) (hf : b.fileBytes = a.fileBytes) : FileBytesInv b :=
  ⟨fun hnw hnt => by rw [hf]; rw [hs] at hnw hnt; exact old.zero hnw hnt⟩

private theorem fileBytesInv_requestStep (a : Monitor) (q e c n) (old : FileBytesInv a) :
    FileBytesInv ((observationPrivate% requestStep) a q e c n) := by
  unfold_observation requestStep
  unfold Id.run
  repeat' (first | inv_have_step | inv_ite_step | inv_pure_step | (intro) | (split))
  all_goals first
    | exact old
    | exact fileBytesInv_of_same old rfl rfl
    | exact fileBytesInv_modify old _
    | (apply fileBytesInv_feed; exact old; trivial)
    | (apply fileBytesInv_feed; exact fileBytesInv_modify old _; (try cases q.setupFailed) <;> trivial)
    | (apply fileBytesInv_feed; exact fileBytesInv_of_same (fileBytesInv_modify old _) rfl rfl; trivial)
    | solve | apply_assumption

private theorem fileBytesInv_fileStep (a : Monitor) (e c n) (old : FileBytesInv a) :
    FileBytesInv ((observationPrivate% fileStep) a e c n) := by
  unfold_observation fileStep
  dsimp only [Id.run, pure, bind]
  cases hp : a.session.phase
  case creating kw keys =>
    dsimp only
    split
    · exact old
    · exact ⟨fun _ _ => by rw [feed_fileBytes_eq]⟩
  case writing kw keys j =>
    dsimp only
    cases e.callFile c with
    | none => exact old
    | some f =>
      dsimp only
      split
      · exact old
      · split
        · exact ⟨fun _ _ => by rw [feed_fileBytes_eq]⟩
        · split
          · exact old
          · split
            · exact ⟨fun hnw _ => (hnw kw keys j hp).elim⟩
            · split
              · exact fileBytesInv_feed old _ trivial
              · split
                · exact ⟨fun hnw _ => (hnw kw keys j hp).elim⟩
                · cases a.session.actions.back? with
                  | none => exact ⟨fun hnw _ => (hnw kw keys j hp).elim⟩
                  | some act =>
                    cases act with
                    | writeModel _ expected _ =>
                      dsimp only
                      split
                      · exact ⟨fun _ _ => by rw [feed_fileBytes_eq]⟩
                      · exact ⟨fun hnw _ => (hnw kw keys j hp).elim⟩
                    | _ => exact ⟨fun hnw _ => (hnw kw keys j hp).elim⟩
  all_goals exact old

private theorem fileBytesInv_observe (a : Monitor) (e : Edge) (old : FileBytesInv a) :
    FileBytesInv (observe installed a e) := by
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine inv_bind_forIn _ _ _ _ old ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals try exact hb
    all_goals try exact fileBytesInv_of_same hb rfl rfl
    all_goals try exact fileBytesInv_accept hb _
  · intro b hb
    inv_have_step
    split
    inv_have_step
    · intro r b hb
      refine inv_bind_forIn _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact fileBytesInv_feed hb' (.nsm raw) trivial
      · intro b hb
        repeat' (first | inv_have_step | inv_ite_step | inv_pure_step | (intro) | (split))
        all_goals first
          | exact hb
          | exact fileBytesInv_of_same hb rfl rfl
          | (apply fileBytesInv_feed; exact hb; trivial)
          | (apply fileBytesInv_feed; exact fileBytesInv_of_same hb rfl rfl; trivial)
          | (apply fileBytesInv_feed; exact fileBytesInv_of_same (fileBytesInv_feed hb .fatal trivial) rfl rfl; trivial)
          | exact fileBytesInv_fileStep b e _ _ hb
          | exact fileBytesInv_requestStep b _ e _ _ hb
          | solve | apply_assumption
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ (fileBytesInv_of_same hb rfl rfl)
      · exact hJ _ _ hb

theorem fileBytesInv_all (h : List Edge) : FileBytesInv (monAt installed h) := by
  have rev : ∀ r : List Edge, FileBytesInv (monAt installed r.reverse) := by
    intro r
    induction r with
    | nil => exact ⟨fun _ _ => rfl⟩
    | cons e r ih =>
      rw [List.reverse_cons]
      have eq : monAt installed (r.reverse ++ [e]) =
          {observe installed (monAt installed r.reverse) e with pos := (monAt installed r.reverse).pos + 1} := by
        simp [monAt, monitor, List.foldl_append]
      rw [eq]
      exact fileBytesInv_of_same (fileBytesInv_observe (monAt installed r.reverse) e ih) rfl rfl
  simpa using rev h.reverse

theorem fileBytes_zero_when_receiving {h : List Edge}
    (recv : Receiving (monAt installed h).session.phase) :
    (monAt installed h).fileBytes = 0 :=
  (fileBytesInv_all h).zero (fun kw keys j hp => by rw [hp] at recv; cases recv)
    (fun t => terminal_not_receiving t recv)

/-! ### 2. `no_child_when_receiving`: `outstandingChild h = none` at every `Receiving` phase -/

/-- At every reached state whose monitor phase is `Receiving`, no child task is outstanding. -/
theorem no_child_when_receiving {h s w} (inv : Invariant installed h s w)
    (recv : Receiving (monAt installed h).session.phase) :
    outstandingChild h = none := by
  rw [Launch.outstandingChild_eq_active installed h inv.endpoint.monitor]
  unfold Launch.activeChild
  cases ha : (monAt installed h).active with
  | none => rfl
  | some j =>
    obtain ⟨q, _, hok⟩ := (Contracts.Attempt.monitor_inv installed (history h)).active j ha
    generalize (monAt installed h).session.phase = p at recv hok
    cases recv <;> cases hok

/-! ### 3. Quiet-suffix cursor preservation (`w.ready = false ∧ w.next = 0`) -/

private theorem channels_session_prefix_step (s : Channels) (op : Option Tid × SocketOp) :
    s.session.size ≤ (let invalid := {s with valid := false}
      match op.2 with
      | .connect id cid port toHost =>
        if op.1 != some pid1 || cid != 3 || toHost || (s.active.lookup id).isSome then invalid else
        {s with active := (id, port) :: s.active, connects := s.connects ++ [port]}
      | .stream id bs =>
        if op.1 != some pid1 then invalid else match s.active.lookup id with
        | some 9000 => {s with heartbeat := s.heartbeat ++ bs}
        | some 5000 => {s with session := s.session ++ bs}
        | _ => invalid
      | .close id =>
        if op.1 == some pid1 && (s.active.lookup id).isSome then
          {s with active := s.active.filter fun p => p.1 != id} else invalid
      | .shutdown _ | .other => invalid).session.size := by
  cases op.2 with
  | connect id cid port toHost =>
    dsimp only; split <;> exact Nat.le_refl _
  | stream id bs =>
    dsimp only
    split
    · exact Nat.le_refl _
    · cases s.active.lookup id with
      | none => exact Nat.le_refl _
      | some port => split <;> simp [ByteArray.size_append]
  | close id =>
    dsimp only; split <;> exact Nat.le_refl _
  | shutdown _ => exact Nat.le_refl _
  | other => exact Nat.le_refl _

private theorem channels_foldl_mono (s : Channels) (ops : List (Option Tid × SocketOp)) :
    s.session.size ≤ (ops.foldl (fun s (t, op) =>
      let invalid := {s with valid := false}
      match op with
      | .connect id cid port toHost =>
        if t != some pid1 || cid != 3 || toHost || (s.active.lookup id).isSome then invalid else
        {s with active := (id, port) :: s.active, connects := s.connects ++ [port]}
      | .stream id bs =>
        if t != some pid1 then invalid else match s.active.lookup id with
        | some 9000 => {s with heartbeat := s.heartbeat ++ bs}
        | some 5000 => {s with session := s.session ++ bs}
        | _ => invalid
      | .close id =>
        if t == some pid1 && (s.active.lookup id).isSome then
          {s with active := s.active.filter fun p => p.1 != id} else invalid
      | .shutdown _ | .other => invalid) s).session.size := by
  induction ops generalizing s with
  | nil => exact Nat.le_refl _
  | cons op rest ih =>
    rw [List.foldl_cons]
    exact Nat.le_trans (channels_session_prefix_step s op) (ih _)

private theorem rawAt_mono (pre post : List Edge) :
    (rawAt installed pre).size ≤ (rawAt installed (pre ++ post)).size := by
  unfold rawAt channels vsockOut history
  rw [List.flatMap_append, List.foldl_append]
  exact channels_foldl_mono _ _

private theorem vsockOut_quiet_append (h0 tail : List Edge)
    (quiet : ∀ e ∈ tail, e.events.filterMap installed.vsock.output = []) :
    vsockOut installed.vsock (history (h0 ++ tail)) = vsockOut installed.vsock (history h0) := by
  unfold vsockOut history
  rw [List.flatMap_append]
  have hNil : tail.flatMap (fun e => (e.events.filterMap installed.vsock.output).map (e.actor, ·)) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro e mem; rw [quiet e mem]; rfl
  rw [hNil, List.append_nil]

private theorem nonceSchedule_empty_iff {ns : List ByteArray} {ready : Bool} {next : Nat}
    (s : NonceSchedule ns ready next) :
    (ready = false → ns = [] ∧ next = 0) ∧ (ns = [] → ready = false ∧ next = 0) := by
  cases s with
  | empty => exact ⟨(fun _ => ⟨rfl, rfl⟩), (fun _ => ⟨rfl, rfl⟩)⟩
  | ready => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | reply _ _ => exact ⟨(fun h => by cases h), (fun h => by simp at h)⟩

/-- Across a suffix with no vsock output events, a pre-READY cursor (`w0.ready = false`)
remains pre-READY with `w.ready = false ∧ w.next = 0`. -/
theorem cursor_zero_of_quiet_suffix {h0 tail s0 w0 s w}
    (inv0 : Invariant installed h0 s0 w0)
    (inv : Invariant installed (h0 ++ tail) s w)
    (hReady0 : w0.ready = false)
    (quiet : ∀ e ∈ tail, e.events.filterMap installed.vsock.output = []) :
    w.ready = false ∧ w.next = 0 := by
  have hOut := vsockOut_quiet_append h0 tail quiet
  have hRaw : rawAt installed (h0 ++ tail) = rawAt installed h0 := by
    unfold rawAt; rw [hOut]
  have hFrames : framesAt installed (h0 ++ tail) = framesAt installed h0 := by
    unfold framesAt sessionFrames; rw [hOut]
  have hPlanEq : planned installed (h0 ++ tail) w = planned installed h0 w0 := by
    unfold planned
    rw [hFrames]
    congr 1
    have t0 := inv0.endpoint.tail
    have t1 := inv.endpoint.tail
    unfold TailSource at t0 t1
    rw [hFrames, hRaw] at t1
    cases hw0 : w0.tail with
    | none =>
      rw [hw0] at t0
      cases hw1 : w.tail with
      | none => rfl
      | some f1 => rw [hw1] at t1; omega
    | some f0 =>
      rw [hw0] at t0
      cases hw1 : w.tail with
      | none => rw [hw1] at t1; omega
      | some f1 =>
        rw [hw1] at t1
        obtain ⟨_, pre0, e0, post0, next0, split0, lo0, hi0, ph0⟩ := t0
        obtain ⟨_, pre1, e1, post1, next1, split1, lo1, hi1, ph1⟩ := t1
        have hLenEq : pre0.length = pre1.length := by
          apply Classical.byContradiction
          intro hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have hPref : ∃ mid, pre1 = (pre0 ++ [e0]) ++ mid := by
              have hTake : pre1.take (pre0.length + 1) = pre0 ++ [e0] := by
                have hA := congrArg (List.take (pre0.length + 1)) split1
                have hB : (h0 ++ tail).take (pre0.length + 1) = pre0 ++ [e0] := by
                  rw [split0, List.append_assoc, List.take_append]
                  simp [List.take_of_length_le (Nat.le_succ _), Nat.add_sub_cancel_left]
                rw [hB] at hA
                rw [List.take_append_of_le_length (by omega)] at hA
                exact hA.symm
              exact ⟨pre1.drop (pre0.length + 1), by rw [← hTake, List.take_append_drop]⟩
            obtain ⟨mid, rfl⟩ := hPref
            have hMono := rawAt_mono (pre0 ++ [e0]) mid
            omega
          · have hPref : ∃ mid, pre0 = (pre1 ++ [e1]) ++ mid := by
              have hTake : pre0.take (pre1.length + 1) = pre1 ++ [e1] := by
                have hA := congrArg (List.take (pre1.length + 1)) split1
                have hB : (h0 ++ tail).take (pre1.length + 1) = pre0.take (pre1.length + 1) := by
                  rw [split0, List.append_assoc, List.take_append_of_le_length (by omega)]
                rw [hB] at hA
                have hC : (pre1 ++ e1 :: post1).take (pre1.length + 1) = pre1 ++ [e1] := by
                  rw [List.take_append]
                  simp [List.take_of_length_le (Nat.le_succ _), Nat.add_sub_cancel_left]
                rw [hC] at hA; exact hA
              exact ⟨pre0.drop (pre1.length + 1), by rw [← hTake, List.take_append_drop]⟩
            obtain ⟨mid, rfl⟩ := hPref
            have hMono := rawAt_mono (pre1 ++ [e1]) mid
            omega
        have hPreEq : pre0 = pre1 := by
          have hA := congrArg (List.take pre0.length) split1
          rw [split0, List.append_assoc, List.take_left, hLenEq, List.take_left] at hA
          exact hA
        rw [← hPreEq, ph0] at ph1
        cases ph1; rfl
  have hEmpty : ((planned installed h0 w0).filterMap sealNonce) = [] :=
    (nonceSchedule_empty_iff inv0.ledger.budget).1 hReady0 |>.1
  rw [← hPlanEq] at hEmpty
  exact (nonceSchedule_empty_iff inv.ledger.budget).2 hEmpty

/-! ### 4. LOAD key (`HistKey`) & NSM document witness from `RecordMemory` at `h0` -/

private theorem loadPhase_to_keyAt {k : ByteArray} :
    ∀ {p : Phase}, LoadPhase k p → Contracts.Reply.keyOf p = some k ∨ Contracts.Reply.base p = .nsm k
  | .nsm k', h => .inr (by unfold LoadPhase at h; rw [h]; rfl)
  | .load k', h => .inl (by unfold LoadPhase at h; rw [h]; rfl)
  | .sending _ next, h => loadPhase_to_keyAt (p := next) h

/-- From `RecordMemory` in `.load key` at `h0`, derives both the `HistKey` agreement and the
NSM document witness at any reached extension `h = h0 ++ tail`, with zero extra premises. -/
theorem loadKey_of_record {h0 tail s w key}
    (inv : Invariant installed (h0 ++ tail) s w)
    (hPhase0 : (monAt installed h0).session.phase = .load key)
    (hSk0 : Spec.Gate.sk (rxAt installed h0) = some key) :
    (∀ k, HistKey installed (h0 ++ tail) k → Spec.Gate.sk (rxAt installed (h0 ++ tail)) = some k) ∧
    (∃ raw d, (rxAt installed (h0 ++ tail)).nsm.head? = some raw ∧ document raw = some d) := by
  have hLeaves : Contracts.Reply.Leaves h0 := by
    rcases Contracts.Reply.leaveInv_all h0 with ⟨hEarly, _⟩ | ⟨hDone, _⟩ | hL
    · change Contracts.Reply.Early (monAt installed h0).session.phase at hEarly
      rw [hPhase0] at hEarly; rcases hEarly with h | h <;> cases h
    · change Contracts.Reply.cls (monAt installed h0).session.phase = .done at hDone
      rw [hPhase0] at hDone; cases hDone
    · exact hL
  obtain ⟨pre0, e0, post0, sk0, raw, doc, split0, one0, hdoc, before0, after0⟩ := hLeaves
  have lateAfter0 : ¬ Contracts.Reply.Early (Contracts.Reply.cutMon (pre0 ++ [e0])).session.phase := by
    rw [after0]; rintro (h | h) <;> cases h
  have hSk0Eq : sk0 = key := by
    have hback := Contracts.Reply.cuts_key_back post0 lateAfter0 (sk := key) (by
      have hEq : (pre0 ++ [e0]) ++ post0 = h0 := by simp [split0]
      rw [hEq]; change Contracts.Reply.keyOf (monAt installed h0).session.phase = some key
      rw [hPhase0]; rfl)
    rw [after0] at hback; simp [Contracts.Reply.keyOf] at hback; exact hback
  subst hSk0Eq
  have hSkH : Spec.Gate.sk (rxAt installed (h0 ++ tail)) = some sk0 := by
    obtain ⟨_, draws, _⟩ := Contracts.Reply.received_prefix installed h0 tail
    exact sk_extends draws hSk0
  have hDocH : ∃ raw d, (rxAt installed (h0 ++ tail)).nsm.head? = some raw ∧ document raw = some d := by
    refine ⟨raw, doc, ?_, hdoc⟩
    have hSplitH : h0 ++ tail = pre0 ++ e0 :: (post0 ++ tail) := by simp [split0]
    rw [Contracts.Reply.nsm_replies_single hSplitH one0 inv.endpoint.nsm]; rfl
  refine ⟨?_, hDocH⟩
  intro k ⟨pre', e', post', split', hLoad, _⟩
  rw [hSkH]; congr 1
  have held := loadPhase_to_keyAt hLoad
  have earlyPre0 : Contracts.Reply.Early (Contracts.Reply.cutMon pre0).session.phase := by
    rw [before0]; exact .inr rfl
  have hSplitH : h0 ++ tail = pre0 ++ e0 :: (post0 ++ tail) := by simp [split0]
  rw [hSplitH] at split'
  rcases List.append_eq_append_iff.mp split'.symm with ⟨a', hpre, _⟩ | ⟨c', hpre', hc⟩
  · subst hpre
    have early' := Contracts.Reply.early_before a' earlyPre0
    have b : Contracts.Reply.base (Contracts.Reply.cutMon pre').session.phase = .nsm k := by
      rcases held with hk | hb
      · rw [Contracts.Reply.early_keyOf early'] at hk; cases hk
      · exact hb
    have := Contracts.Reply.cuts_nsm a' b earlyPre0
    rw [before0] at this; cases this; rfl
  · cases c' with
    | nil =>
      simp at hpre'; subst hpre'
      have b : Contracts.Reply.base (Contracts.Reply.cutMon pre').session.phase = .nsm k := by
        rcases held with hk | hb
        · rw [Contracts.Reply.early_keyOf earlyPre0] at hk; cases hk
        · exact hb
      rw [before0] at b; cases b; rfl
    | cons x c'' =>
      simp only [List.cons_append, List.cons.injEq] at hc
      obtain ⟨hx, _⟩ := hc; subst hx
      have hp : pre' = (pre0 ++ [e0]) ++ c'' := by simp [hpre']
      subst hp
      have late := Contracts.Reply.cuts_late c'' lateAfter0
      have hk : Contracts.Reply.keyOf (Contracts.Reply.cutMon ((pre0 ++ [e0]) ++ c'')).session.phase = some k := by
        rcases held with hk | hb
        · exact hk
        · exact absurd (.inr (Contracts.Reply.cls_of_base_nsm hb)) late
      have := Contracts.Reply.cuts_key_back c'' lateAfter0 hk
      rw [after0] at this; simp [Contracts.Reply.keyOf] at this; exact this

/-! ### 5. Exact `Spec.Gate.step` dispatch for LOAD (`tag = 4`) and WEIGHTS (`tag = 3`) -/

private theorem encoded_body_extract (f : Frame) (_small : f.body.size < 2^32) :
    f.encode.extract 8 (8 + f.body.size) = f.body := by
  have hLead : ("ZG1".toUTF8.push f.kind ++ Hpke.be 4 f.body.size).size = 8 := by
    simp [ByteArray.size_append, be_size, show "ZG1".utf8ByteSize = 3 by decide]
  unfold Frame.encode
  exact ByteArray.extract_append_eq_right hLead.symm (by rw [hLead])

/-- Executing `Spec.Gate.step` on an empty-pending `.load key` session with an encoded
97-byte tag-4 frame directly matches `LoadEntry`'s phase formula. -/
theorem step_load_frame (sess : Session) (key body : ByteArray)
    (hPhase : sess.phase = .load key) (hSize : body.size = 97) :
    (Spec.Gate.step {sess with pending := .empty} (.wire (Frame.mk 4 body).encode)).phase =
      (match openLoad key body with
       | some (kw, keys) => .creating kw keys
       | none => .sending fail .paused) := by
  have hEncSize : (Frame.mk 4 body).encode.size = 8 + 97 := by
    rw [wire_size, hSize]
  obtain ⟨hMagic, hTag, hLen, hBody⟩ := encoded_fields (Frame.mk 4 body) (by rw [hSize]; decide)
  have hBodyEq : (Frame.mk 4 body).encode.extract 8 (8 + 97) = body := by
    rw [← hSize]; exact encoded_body_extract ⟨4, body⟩ (by rw [hSize]; decide)
  have hRest : (Frame.mk 4 body).encode.extract (8 + 97) (Frame.mk 4 body).encode.size = .empty := by
    apply ByteArray.extract_eq_empty_iff.mpr; simp [hEncSize]
  unfold Spec.Gate.step
  have hAdv : (sessionPrivate% advance) {sess with pending := .empty} (.wire (Frame.mk 4 body).encode) =
      {sess with pending := (Frame.mk 4 body).encode} := by
    unfold_session advance; rw [hPhase]; simp [ByteArray.empty_append]
  rw [hAdv]
  dsimp only
  have hFuel : (Frame.mk 4 body).encode.size / 8 + 1 = 14 := by rw [hEncSize]
  rw [hFuel]
  unfold_session drain
  have hRead : (sessionPrivate% reading) sess.phase = true := by rw [hPhase]; rfl
  have hTagVal : (Frame.mk 4 body).encode[3]! = 4 := hTag
  have hLenVal : Hpke.fromBE ((Frame.mk 4 body).encode.extract 4 8) = 97 := hLen.trans hSize
  have hOk : lengthOk sess.phase 4 97 = true := by rw [hPhase]; rfl
  simp only [Id.run, pure, hRead, Bool.not_true, Bool.false_or, hEncSize,
    show ¬ (8 + 97 < 8) by omega, decide_false, ↓reduceIte, hMagic, bne_self_eq_false,
    hTagVal, hLenVal, hOk, show ¬ (8 + 97 < 8 + 97) by omega, hBodyEq]
  unfold_session dispatch
  rw [hPhase]
  cases hOpen : openLoad key body with
  | none =>
    simp only [hOpen]
    unfold_session drain
    simp only [Id.run]
    unfold_session rejectLoad; unfold_session sendFrame; unfold_session emit; rfl
  | some p =>
    rcases p with ⟨kw, keys⟩
    simp only [hOpen]
    unfold_session drain
    simp only [Id.run]
    unfold_session emit; rfl

/-- Executing `Spec.Gate.step` on an empty-pending `.weights kw keys j` session with an encoded
`(chunkSize j + 16)`-byte tag-3 frame whose `openChunk` returns `some plain` transitions directly
into `.writing kw keys j` with `.writeModel j plain (j + 1 == chunkCount)` at `actions.back?`. -/
theorem step_weights_frame (sess : Session) (kw : ByteArray) (keys : Keys) (j : Nat)
    (chunk plain : ByteArray) (hPhase : sess.phase = .weights kw keys j)
    (hSize : chunk.size = chunkSize j + 16) (hOpen : openChunk kw j chunk = some plain) :
    (Spec.Gate.step {sess with pending := .empty} (.wire (Frame.mk 3 chunk).encode)).phase =
      .writing kw keys j ∧
    (Spec.Gate.step {sess with pending := .empty} (.wire (Frame.mk 3 chunk).encode)).actions.back? =
      some (.writeModel j plain (j + 1 == chunkCount)) := by
  have hSmall : chunk.size < 2^32 := by
    rw [hSize]; unfold chunkSize; split <;> decide
  have hEncSize : (Frame.mk 3 chunk).encode.size = 8 + (chunkSize j + 16) := by
    rw [wire_size, hSize]
  obtain ⟨hMagic, hTag, hLen, _⟩ := encoded_fields (Frame.mk 3 chunk) hSmall
  have hBodyEq : (Frame.mk 3 chunk).encode.extract 8 (8 + (chunkSize j + 16)) = chunk := by
    rw [← hSize]; exact encoded_body_extract ⟨3, chunk⟩ hSmall
  have hRest : (Frame.mk 3 chunk).encode.extract (8 + (chunkSize j + 16)) (Frame.mk 3 chunk).encode.size = .empty := by
    apply ByteArray.extract_eq_empty_iff.mpr; simp [hEncSize]
  unfold Spec.Gate.step
  have hAdv : (sessionPrivate% advance) {sess with pending := .empty} (.wire (Frame.mk 3 chunk).encode) =
      {sess with pending := (Frame.mk 3 chunk).encode} := by
    unfold_session advance; rw [hPhase]; simp [ByteArray.empty_append]
  rw [hAdv]
  dsimp only
  have hFuelPos : 0 < (Frame.mk 3 chunk).encode.size / 8 := by
    rw [hEncSize]; omega
  generalize hFuel : (Frame.mk 3 chunk).encode.size / 8 = fuel at hFuelPos ⊢
  unfold_session drain
  have hRead : (sessionPrivate% reading) sess.phase = true := by rw [hPhase]; rfl
  have hTagVal : (Frame.mk 3 chunk).encode[3]! = 3 := hTag
  have hLenVal : Hpke.fromBE ((Frame.mk 3 chunk).encode.extract 4 8) = chunkSize j + 16 := hLen.trans hSize
  have hOk : lengthOk sess.phase 3 (chunkSize j + 16) = true := by rw [hPhase]; simp [lengthOk]
  simp only [Id.run, pure, hRead, Bool.not_true, Bool.false_or, hEncSize,
    show ¬ (8 + (chunkSize j + 16) < 8) by omega, decide_false, ↓reduceIte, hMagic, bne_self_eq_false,
    hTagVal, hLenVal, hOk, show ¬ (8 + (chunkSize j + 16) < 8 + (chunkSize j + 16)) by omega, hBodyEq]
  unfold_session dispatch
  rw [hPhase]; simp only [hOpen]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hFuelPos)
  rw [hk]
  unfold_session drain
  have hNr : (sessionPrivate% reading) (.writing kw keys j) = false := rfl
  unfold_session emit
  simp only [Id.run, pure, hNr]
  exact ⟨rfl, by simp [Array.back?_push]⟩

end ProvableZdr.Gate.Proof.Receive
