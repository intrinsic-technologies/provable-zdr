import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReplyIndex
import ProvableZdr.Gate.Contracts.Reply.LoadKey

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser Pid1Entries.Reply Contracts.Reply
open Contracts.Attempt (advance_def pause_def emit_def sendFrame_def sealBeforeSleep_def noChild_def reading_def)

set_option quotPrecheck false
local notation "Adv" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Dispatch" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.dispatch
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading

/-- After the first READY, FAIL always has a recoverable continuation. A REP at
counter overflow may still have the paused continuation. -/
def AfterReady : Phase → Prop
  | .ready .. | .starting .. | .forking .. | .waitingToKill .. | .collecting .. | .waitingToReply ..
  | .truncating | .retryTruncate | .paused => True
  | .sending f next => (next = .paused → f ≠ fail) ∧ AfterReady next
  | _ => False

private theorem rep_ne_fail {k i raw f} (enc : sealRep k i raw = some f) : f ≠ fail := by
  intro eq
  exact (by decide : (0x82 : UInt8) ≠ fail.kind) ((Contracts.Attempt.sealRep_kind enc).symm.trans (congrArg Frame.kind eq))

set_option maxHeartbeats 4000000 in
private theorem after_advance {s : Session} {input : Input} (served : AfterReady s.phase) (prov : Prov s.phase) :
    AfterReady (Adv s input).phase := by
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
    | (obtain ⟨plain,enc⟩ := prov
       exact ⟨fun _ => rep_ne_fail enc,trivial⟩)

private theorem after_step {s : Session} {i : Input} (old : AfterReady s.phase) (prov : Prov s.phase) :
    AfterReady (step s i).phase := by
  have adv : AfterReady (Adv s i).phase := after_advance old prov
  rcases step_cases s i with eq | eq | ⟨f,rest,reading,eq⟩
  · simpa only [eq] using adv
  · rw [eq]; trivial
  · rw [eq]
    cases ph : (Adv s i).phase with
    | ready k j =>
      rw [dispatch_ready (t := {Adv s i with pending := rest}) ph]
      split <;> (try split) <;> (try split) <;> simp [AfterReady]
    | _ => rw [ph] at adv reading; first | exact adv.elim | simp [reading_def] at reading

private theorem after_fold {s : Session} (ins : List Input) (served : AfterReady s.phase) (prov : Prov s.phase) :
    AfterReady (ins.foldl step s).phase := by
  induction ins generalizing s with
  | nil => exact served
  | cons i rest ih => exact ih (after_step served prov) (prov_step prov)

/-- Any suffix after a READY cut excludes the terminal FAIL produced by rejecting LOAD or WEIGHTS. -/
theorem after_ready_suffix {h : List Edge} (served : AfterReady (cutMon h).session.phase) (tail : List Edge) :
    AfterReady (cutMon (h ++ tail)).session.phase := by
  induction tail generalizing h with
  | nil => simpa using served
  | cons x xs ih =>
    rw [show h ++ x :: xs = (h ++ [x]) ++ xs by simp]
    apply ih (h := h ++ [x])
    obtain ⟨ins,session,_⟩ := observe_shape (cutMon h) x
    rw [(monAt_snoc h x).1,session]
    exact after_fold ins served (prov_monAt h)

theorem AfterReady.nonterminal {p : Phase} (old : AfterReady p) : p ≠ .sending fail .paused := by
  rintro rfl
  exact old.1 rfl rfl

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
