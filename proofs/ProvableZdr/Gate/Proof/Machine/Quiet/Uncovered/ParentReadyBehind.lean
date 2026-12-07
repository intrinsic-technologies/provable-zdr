import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentAfterReady
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentSendHistory

/-! # READY behind the session

`ReadyBehind`: the session serves, or sends a frame other than READY on to a phase that is itself
behind READY, or has ended. Unlike `AfterReady`, READY in flight (`.sending f (.ready ..)` with
kind `0x85`) is not behind. Only the last WEIGHTS chunk seals READY, so a session never comes back:
`ready_behind_suffix` carries it along any longer history (the steps of `after_ready_suffix`).

`behind_at_rep_store`: at the REP arm's counter store `0x400fa2` the history is behind READY. The
store sits on the REP CALL's measured return checks, so its send returned (`ReturnedSend`); the
CALL was the REP CALL `0x400f7d` (`send_history`), where the session was sending a kind `0x82`
frame (`PreparedSend.kindAtCall`). -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser Pid1Entries.Reply Contracts.Reply
open Contracts.Attempt (advance_def pause_def emit_def sendFrame_def sealBeforeSleep_def noChild_def reading_def)

set_option quotPrecheck false
local notation "Adv" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance

/-- READY is behind the session: a serving or ended phase, or a frame other than READY on its way
to one. -/
def ReadyBehind : Phase → Prop
  | .ready .. | .starting .. | .forking .. | .waitingToKill .. | .collecting .. | .waitingToReply ..
  | .truncating | .retryTruncate | .paused => True
  | .sending f next => f.kind ≠ 0x85 ∧ ReadyBehind next
  | _ => False

private theorem rep_not_ready {k i raw f} (enc : sealRep k i raw = some f) : f.kind ≠ 0x85 := by
  rw [Contracts.Attempt.sealRep_kind enc]; decide

set_option maxHeartbeats 4000000 in
private theorem behind_advance {s : Session} {input : Input} (served : ReadyBehind s.phase)
    (prov : Prov s.phase) : ReadyBehind (Adv s input).phase := by
  revert served prov
  rw [advance_def]
  cases hp : s.phase <;> intro served prov <;> try exact served.elim
  all_goals cases input <;> simp only [pause_def,emit_def,sendFrame_def,sealBeforeSleep_def,noChild_def,hp]
  all_goals (repeat' split)
  all_goals (try reply_phase_eqs)
  all_goals (try simp only [hp])
  all_goals first
    | trivial
    | exact served
    | exact served.2
    | exact ⟨by decide, trivial⟩
    | (obtain ⟨plain,enc⟩ := prov
       exact ⟨rep_not_ready enc,trivial⟩)

private theorem behind_step {s : Session} {i : Input} (old : ReadyBehind s.phase) (prov : Prov s.phase) :
    ReadyBehind (step s i).phase := by
  have adv : ReadyBehind (Adv s i).phase := behind_advance old prov
  rcases step_cases s i with eq | eq | ⟨f,rest,reading,eq⟩
  · simpa only [eq] using adv
  · rw [eq]; trivial
  · rw [eq]
    cases ph : (Adv s i).phase with
    | ready k j =>
      rw [dispatch_ready (t := {Adv s i with pending := rest}) ph]
      split <;> (try split) <;> (try split) <;> simp [ReadyBehind, fail_kind]
    | _ => rw [ph] at adv reading; first | exact adv.elim | simp [reading_def] at reading

private theorem behind_fold {s : Session} (ins : List Input) (served : ReadyBehind s.phase)
    (prov : Prov s.phase) : ReadyBehind (ins.foldl step s).phase := by
  induction ins generalizing s with
  | nil => exact served
  | cons i rest ih => exact ih (behind_step served prov) (prov_step prov)

/-- Once behind READY, the session stays behind it along any longer history. -/
theorem ready_behind_suffix {h : List Edge} (served : ReadyBehind (cutMon h).session.phase)
    (tail : List Edge) : ReadyBehind (cutMon (h ++ tail)).session.phase := by
  induction tail generalizing h with
  | nil => simpa using served
  | cons x xs ih =>
    rw [show h ++ x :: xs = (h ++ [x]) ++ xs by simp]
    apply ih (h := h ++ [x])
    obtain ⟨ins,session,_⟩ := observe_shape (cutMon h) x
    rw [(ProvableZdr.Gate.Contracts.Reply.monAt_snoc h x).1,session]
    exact behind_fold ins served (prov_monAt h)

/-- READY in flight is not behind the session. -/
theorem not_behind_ready {f : Frame} {next : Phase} (kind : f.kind = 0x85) :
    ¬ ReadyBehind (.sending f next) :=
  fun b => b.1 kind

/-- The frame a REP CALL sends is a REP, so its continuation serves or has ended. -/
private theorem behind_rep_send {f : Frame} {next : Phase} (prov : SendProv f next) (kind : f.kind = 0x82) :
    ReadyBehind (.sending f next) := by
  refine ⟨by rw [kind]; decide, ?_⟩
  rcases prov with ⟨rfl, -⟩ | ⟨k81, -⟩ | ⟨keys, sealed, -⟩ | ⟨keys, i, plain, -, rfl⟩
  · rw [fail_kind] at kind; exact absurd kind (by decide)
  · rw [k81] at kind; exact absurd kind (by decide)
  · rw [sealReady_kind sealed] at kind; exact absurd kind (by decide)
  · split <;> trivial

open LinuxUserPrelude Pid1Entries Sub.Kept in
private theorem nonempty_at {h s w} (inv : Invariant installed h s w) (pc : s.RIP.toNat = 0x400fa2) :
    h ≠ [] := by
  cases inv.reached with
  | snoc => simp
  | boot _ loaded =>
    rw [(boot_machine (img := Img.image) rfl loaded).entry] at pc
    exact absurd pc (by decide)

/-- At the REP arm's counter store the history is behind READY. -/
theorem behind_at_rep_store {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x400fa2) :
    ReadyBehind (cutMon h).session.phase := by
  have zone : (sendLeg 2).2.1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ (sendLeg 2).2.2 := by
    rw [pc]; decide
  obtain ⟨writes, issuedAt⟩ := send_history 2 inv src sel zone
  obtain ⟨finish, ret, f, next, returned⟩ :=
    (inv.endpoint.refined.wire (nonempty_at inv pc)).returnedSend sel writes (by rw [pc]; decide)
  obtain ⟨pre, callPre, issued, post, old, atReturn, ch, b, j, c, split, last, -, -, -, -, pending, -⟩ :=
    returned.completed
  have callAt : issued.before.RIP.toNat = 0x400f7d := (issuedAt last).trans (by decide)
  have kind : f.kind = 0x82 := by
    have k := pending.prepared.kindAtCall pending.pc
    rw [callAt] at k
    exact (Option.some.inj ((by decide : writeKind 0x400f7d = some 0x82).symm.trans k)).symm
  have prov := prov_monAt pre
  rw [pending.phase] at prov
  have behind : ReadyBehind (cutMon pre).session.phase := by
    show ReadyBehind (monAt installed pre).session.phase
    rw [pending.phase]
    exact behind_rep_send prov kind
  rw [split]
  exact ready_behind_suffix behind (finish :: post)

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
