import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReplyIndex
import ProvableZdr.Gate.Contracts.Wire.PacketSources

/-! # `SendSync` at the edges that produce an `Effect`

`SendSync m h w e v` (the wire step and the session agree on the frame being sent) is the one
premise of `Reply.replyIndex_step` the producers of an edge's `Effect` must give.

* Quiet producers (`WireDelta.keep`, plan unchanged): `SendSync.quietBy` from a `stay` fact, and its
  special cases `silent` (the session phase is unchanged), `notSending` (the edge starts outside a
  send), `toCleanup` (it ends in a terminal phase).
* Write producers (`PendingSend`): `SendSync.of_pending`, and `SendSync.of_positive` for every packet
  that carries at least one byte, where the frame is in the plan once the edge is taken. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.Reply
open Spec Spec.Gate

theorem planned_ne_snoc {xs : List Frame} {f : Frame} : xs ≠ xs ++ [f] := by
  intro eq
  have := congrArg List.length eq
  simp at this

/-- An edge that leaves the plan alone and does not end a send (the shape's `SendSync.quiet`). -/
theorem SendSync.quietBy {m h w e} (plan : planned m (h ++ [e]) w = planned m h w)
    (stay : ∀ f nx, (monAt m h).session.phase = .sending f nx →
      (monAt m (h ++ [e])).session.phase = .sending f nx ∨
        cleanup (monAt m (h ++ [e])).session.phase) : SendSync m h w e w := by
  refine ⟨fun f grew => ?_, fun f nx sending moved live => ?_⟩
  · rw [plan] at grew
    exact (planned_ne_snoc grew).elim
  · rcases stay f nx sending with same | done
    · exact (moved same).elim
    · exact (live done).elim

/-- The session phase is unchanged. -/
theorem SendSync.silent {m h w e} (plan : planned m (h ++ [e]) w = planned m h w)
    (same : (monAt m (h ++ [e])).session.phase = (monAt m h).session.phase) :
    SendSync m h w e w :=
  SendSync.quietBy plan fun _ _ sending => .inl (same.trans sending)

/-- The edge starts outside a send. -/
theorem SendSync.notSending {m h w e} (plan : planned m (h ++ [e]) w = planned m h w)
    (out : ∀ f nx, (monAt m h).session.phase ≠ .sending f nx) : SendSync m h w e w :=
  SendSync.quietBy plan fun f nx sending => (out f nx sending).elim

/-! ### Edges whose call completes no session write -/

section NoSent
open ProvableZdr.Gate.Contracts.Attempt (advance_def pause_def emit_def reading_def feed_def
  modifyAttempt_session requestStep_def fileStep_def)
open ProvableZdr.Gate.Contracts.Reply (step_cases feed_eff gen_bind_forIn)

set_option quotPrecheck false
local notation "Adv" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading
local notation "ModifyAttempt" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.modifyAttempt
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

/-- The monitor feeds the session `.sent` only for a pid1 write to the session peer that returned.
An edge whose call is not such a write (no call, another thread, another syscall, no result, or
another peer) completes no session write. -/
def NoSentCall (m : Model) (e : Edge) : Prop :=
  ∀ c, e.call = some c → c.tid = pid1 → c.nr = 1 → ∀ n, c.result = some n →
    (e.callFile c).bind (m.vsock.peer e.before) ≠ some (3,5000)

theorem NoSentCall.of_nr {m e} (nr : ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 1) :
    NoSentCall m e :=
  fun c hc pid one => (nr c hc pid one).elim

theorem NoSentCall.of_nonwrite {m e c} (call : e.call = some c) (nr : c.nr ≠ 1) :
    NoSentCall m e := by
  apply NoSentCall.of_nr
  intro d found _
  cases Option.some.inj (call.symm.trans found)
  exact nr

theorem NoSentCall.of_tid {m e} (tid : ∀ c, e.call = some c → c.tid ≠ pid1) : NoSentCall m e :=
  fun c hc pid => (tid c hc pid).elim

theorem NoSentCall.of_peer {m e}
    (peer : ∀ c, e.call = some c → c.tid = pid1 → c.nr = 1 →
      (e.callFile c).bind (m.vsock.peer e.before) ≠ some (3,5000)) : NoSentCall m e :=
  fun c hc pid one _ _ => peer c hc pid one

/-- The edge's call does not complete the session write of `f` (it may write part of it, or fail:
the monitor then feeds `.sent false`, which pauses the session). -/
def NoFullWrite (m : Model) (e : Edge) (f : Frame) : Prop :=
  ∀ c, e.call = some c → c.tid = pid1 → c.nr = 1 → ∀ n, c.result = some n →
    (e.callFile c).bind (m.vsock.peer e.before) = some (3,5000) → n ≠ Int.ofNat f.encode.size

theorem NoSentCall.full {m e} (ns : NoSentCall m e) (f : Frame) : NoFullWrite m e f :=
  fun c hc pid one n r peer => (ns c hc pid one n r peer).elim

/-- A write that returned less than the frame (an error or a short count). -/
theorem NoFullWrite.of_short {m e c f} {r : Int} (call : e.call = some c)
    (result : c.result = some r) (short : r < Int.ofNat f.encode.size) : NoFullWrite m e f := by
  intro d hd _ _ n hn _ eq
  obtain rfl := Option.some.inj (call.symm.trans hd)
  obtain rfl := Option.some.inj (result.symm.trans hn)
  rw [eq] at short
  exact Int.lt_irrefl _ short

/-- A write that has not returned. -/
theorem NoFullWrite.of_stalled {m e c f} (call : e.call = some c) (stalled : c.result = none) :
    NoFullWrite m e f := by
  intro d hd _ _ n hn
  obtain rfl := Option.some.inj (call.symm.trans hd)
  rw [stalled] at hn
  cases hn

/-- The inputs other than a write completion. -/
def notSent : Input → Bool
  | .sent _ => false
  | _ => true

/-- The session still sends `f` (then `nx`), or has reached cleanup. -/
def Stay (f : Frame) (nx : Phase) (b : Monitor) : Prop :=
  b.session.phase = .sending f nx ∨ cleanup b.session.phase

theorem adv_stay {s : Session} {input : Input} {f nx} (hp : s.phase = .sending f nx)
    (ns : notSent input = true) :
    (Adv s input).phase = .sending f nx ∨ cleanup (Adv s input).phase := by
  rw [advance_def]
  cases input <;> (try cases ns) <;> simp only [hp, pause_def]
  all_goals (repeat' split)
  all_goals (try reply_phase_eqs)
  all_goals first
    | exact .inl rfl
    | exact .inl hp
    | exact .inr True.intro
    | (left; simp_all)
    | (right; simp_all [cleanup])

theorem adv_sent_false {s : Session} {g nx} (hp : s.phase = .sending g nx) :
    cleanup (Adv s (.sent false)).phase := by
  rw [advance_def, hp]
  simp only [pause_def]
  all_goals (repeat' split)
  all_goals (try reply_phase_eqs)
  all_goals first
    | exact True.intro
    | simp_all [cleanup]

theorem step_of_adv {s : Session} {input : Input} {f nx}
    (a : (Adv s input).phase = .sending f nx ∨ cleanup (Adv s input).phase) :
    (step s input).phase = .sending f nx ∨ cleanup (step s input).phase := by
  rcases step_cases s input with e | e | ⟨g, rest, rd, e⟩
  · rw [e]; exact a
  · rw [e]; exact .inr True.intro
  · exfalso
    rcases a with a | a
    · rw [a] at rd
      simp [reading_def] at rd
    · rw [cleanup_reading a] at rd
      cases rd

theorem step_stay {s : Session} {input : Input} {f nx}
    (hp : s.phase = .sending f nx ∨ cleanup s.phase) (ns : notSent input = true) :
    (step s input).phase = .sending f nx ∨ cleanup (step s input).phase := by
  rcases hp with hp | c
  · exact step_of_adv (adv_stay hp ns)
  · exact .inr (cleanup_step c)

theorem step_sent_false {s : Session} {f nx}
    (hp : s.phase = .sending f nx ∨ cleanup s.phase) :
    (step s (.sent false)).phase = .sending f nx ∨ cleanup (step s (.sent false)).phase := by
  rcases hp with hp | c
  · exact step_of_adv (.inr (adv_sent_false hp))
  · exact .inr (cleanup_step c)

theorem Stay.feed {f nx} {b : Monitor} {input : Input} (hb : Stay f nx b)
    (ns : notSent input = true) : Stay f nx (Feed b input) := by
  unfold Stay
  rw [(feed_eff b input).1]
  exact step_stay hb ns

/-- The monitor's write completion on an edge that does not write all of `f`. -/
theorem Stay.feed_sent {m : Model} {e : Edge} {f nx} {c : Call} {n : Int} {b : Monitor}
    {frame : Frame} {nx' : Phase} {v : Bool} (full : NoFullWrite m e f) (hb : Stay f nx b)
    (hc : e.call = some c) (ht : ¬(c.tid != pid1) = true) (hn : (c.nr == 1) = true)
    (hr : c.result = some n)
    (hp : ((e.call.bind fun x => e.callFile x).bind (m.vsock.peer e.before) == some (3,5000)) = true)
    (heq : b.session.phase = .sending frame nx') :
    Stay f nx (Feed {b with valid := v} (.sent (n == Int.ofNat frame.encode.size))) := by
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at ht
  simp only [beq_iff_eq] at hn hp
  rw [hc, Option.bind_some] at hp
  have ne := full c hc ht hn n hr hp
  have hf : (n == Int.ofNat frame.encode.size) = false := by
    rcases hb with same | cl
    · rw [heq] at same
      cases same
      simpa using ne
    · rw [heq] at cl
      exact cl.elim
  rw [hf]
  unfold Stay
  rw [(feed_eff _ _).1]
  exact step_sent_false hb

theorem Stay.of_eq {f nx} {b x : Monitor} (hb : Stay f nx b) (s : x.session = b.session) :
    Stay f nx x := by
  unfold Stay
  rw [s]
  exact hb

theorem Stay.accept {f nx} {b : Monitor} {bs : ByteArray} (hb : Stay f nx b) :
    Stay f nx (acceptBytes b bs) :=
  hb.of_eq (ProvableZdr.Gate.Contracts.Reply.acceptBytes_keep b bs).1

macro "stay_leaf" : tactic => `(tactic|
  (repeat' (first
      | assumption
      | (refine Stay.feed ?_ rfl)
      | (refine Stay.of_eq ?_ (modifyAttempt_session _ _))
      | (refine Stay.accept ?_))
   done))

theorem Stay.requestStep {f nx} {b : Monitor} {q e c n} (hb : Stay f nx b) :
    Stay f nx (RequestStep b q e c n) := by
  rw [requestStep_def]
  generalize requestDeadlines = rd
  dsimp only [Id.run]
  repeat' split
  all_goals stay_leaf

theorem Stay.fileStep {f nx} {b : Monitor} {e c n} (hb : Stay f nx b) :
    Stay f nx (FileStep b e c n) := by
  rw [fileStep_def]
  simp only [Id.run]
  repeat' split
  all_goals stay_leaf

set_option maxHeartbeats 4000000 in
/-- An edge that does not complete the write of `f` keeps its send going, or reaches cleanup. -/
theorem observe_stay {m : Model} {a : Monitor} {e : Edge} {f nx} (full : NoFullWrite m e f)
    (hp : Stay f nx a) : Stay f nx (observe m a e) := by
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine gen_bind_forIn (Q := Stay f nx) _ _ _ _ hp ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | exact Stay.accept hb
  · intro b hb
    inv_have_step
    split
    gen_jp_step (Stay f nx)
    · intro r b hb
      refine gen_bind_forIn (Q := Stay f nx) _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact Stay.feed (input := .nsm raw) hb' rfl
      · intro b hb
        repeat' (first
          | gen_jp_step (Stay f nx)
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals first
          | exact hb
          | exact Stay.requestStep hb
          | exact Stay.fileStep hb
          | stay_leaf
          | (apply Stay.feed_sent full <;> assumption)
          | (apply_assumption; done)
          | skip
        all_goals fail "leaf"
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ hb
      · exact hJ _ _ hb

end NoSent

/-- An edge that does not complete the write of the frame being sent, at an unchanged plan. -/
theorem SendSync.noFull {m h w e} (plan : planned m (h ++ [e]) w = planned m h w)
    (full : ∀ f nx, (monAt m h).session.phase = .sending f nx → NoFullWrite m e f) :
    SendSync m h w e w :=
  SendSync.quietBy plan fun f nx sending => by
    have st := observe_stay (a := monAt m h) (full f nx sending) (.inl sending)
    unfold Stay at st
    rw [← monAt_snoc] at st
    exact st

/-- An edge whose call completes no session write, at an unchanged plan. -/
theorem SendSync.noSent {m h w e} (plan : planned m (h ++ [e]) w = planned m h w)
    (ns : NoSentCall m e) : SendSync m h w e w :=
  SendSync.noFull plan fun f _ _ => ns.full f

/-- An edge of the send of `f`: the plan grows by `f` or not at all, and the session leaves the
send (other than for cleanup) only with `f` in the plan. -/
theorem SendSync.of_pending {m h w e v f next}
    (phase : (monAt m h).session.phase = .sending f next)
    (plan : planned m (h ++ [e]) v = planned m h w ∨ planned m (h ++ [e]) v = planned m h w ++ [f])
    (finish : (monAt m (h ++ [e])).session.phase ≠ .sending f next →
      ¬ cleanup (monAt m (h ++ [e])).session.phase → f ∈ planned m (h ++ [e]) v) :
    SendSync m h w e v := by
  refine ⟨fun g grew => ?_, fun g nx sending moved live => ?_⟩
  · rcases plan with same | snoc
    · rw [same] at grew
      exact (planned_ne_snoc grew).elim
    · rw [snoc] at grew
      have := List.append_cancel_left grew
      simp only [List.cons.injEq, and_true] at this
      exact ⟨next, this ▸ phase⟩
  · rw [phase] at sending
    cases sending
    exact finish moved live

/-- After a packet of the pending send that carries a byte, its frame is planned. -/
theorem mem_planned_of {m h e c w pre issued old ch f next b j v}
    (p : PendingSend m h e c w pre issued old ch f next b j)
    (plan : planned m (h ++ [e]) v =
      planned m h w ++ (if (monAt m h).sentBytes = 0 then [f] else [])) :
    f ∈ planned m (h ++ [e]) v := by
  rw [plan]
  by_cases initial : (monAt m h).sentBytes = 0
  · simp [initial]
  · have cur := p.cursor
    rw [if_neg initial] at cur
    simp only [initial, ite_false, List.append_nil, planned, cur.1, Option.toList_some]
    exact List.mem_append_right _ (List.mem_singleton_self f)

/-- A packet of the pending send that carries at least one byte (`positive_packet_cursor`,
`first_packet_reserves_cursor`). -/
theorem SendSync.of_positive {m h e c w pre issued old ch f next b j v}
    (p : PendingSend m h e c w pre issued old ch f next b j)
    (plan : planned m (h ++ [e]) v =
      planned m h w ++ (if (monAt m h).sentBytes = 0 then [f] else [])) :
    SendSync m h w e v := by
  refine SendSync.of_pending p.phase ?_ fun _ _ => mem_planned_of p plan
  by_cases initial : (monAt m h).sentBytes = 0
  · exact .inr (by simpa [initial] using plan)
  · exact .inl (by simpa [initial] using plan)

/-- Any edge of the pending send (`pending_wire`): when nothing was sent before it and the plan
stays, the edge must not complete the write. -/
theorem SendSync.of_wire {m h e c w pre issued old ch f next b j v}
    (p : PendingSend m h e c w pre issued old ch f next b j)
    (plan : planned m (h ++ [e]) v = planned m h w ∨
      planned m (h ++ [e]) v = planned m h w ++ [f] ∧ (siteAt h e.before).output = some f.kind)
    (zero : (monAt m h).sentBytes = 0 → planned m (h ++ [e]) v = planned m h w →
      NoFullWrite m e f) :
    SendSync m h w e v := by
  refine SendSync.of_pending p.phase (plan.imp id (·.1)) fun moved live => ?_
  rcases plan with same | ⟨snoc, _⟩
  · by_cases initial : (monAt m h).sentBytes = 0
    · exfalso
      have st := observe_stay (a := monAt m h) (zero initial same) (.inl p.phase)
      unfold Stay at st
      rw [← monAt_snoc] at st
      rcases st with s | s
      · exact moved s
      · exact live s
    · have cur := p.cursor
      rw [if_neg initial] at cur
      rw [same]
      simp only [planned, cur.1, Option.toList_some]
      exact List.mem_append_right _ (List.mem_singleton_self f)
  · rw [snoc]
    exact List.mem_append_right _ (List.mem_singleton_self f)

end ProvableZdr.Gate.Proof.Pid1Entries.Reply

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate Pid1Entries.Reply

/-- The frame reserved or completed on this edge agrees with the session. -/
theorem Invariant.index_of_sync {h s w e v} (inv : Invariant installed h s w)
    (wire : WireDelta (rxAt installed (h ++ [e])) (planned installed h w) w
      (planned installed (h ++ [e]) v) v)
    (sync : SendSync installed h w e v) : ReplyIndex installed (h ++ [e]) v :=
  replyIndex_step_installed inv.index
    (wire.ledger (inv.ledger.rebase (Contracts.Wire.packet_sources_extend ..))) wire sync

theorem Invariant.index_of_keep {h s w e} (inv : Invariant installed h s w)
    (plan : planned installed (h ++ [e]) w = planned installed h w)
    (sync : SendSync installed h w e w) : ReplyIndex installed (h ++ [e]) w :=
  inv.index_of_sync (plan ▸ .keep rfl rfl) sync

end ProvableZdr.Gate.Proof
