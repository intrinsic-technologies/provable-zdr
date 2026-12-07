import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReplyIndex
import ProvableZdr.Gate.Contracts.Wire.Frames

/-! A session sending a DOC obtained its body from a successful bounded NSM decode. -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate Pid1Entries.Reply
open Contracts.Attempt (advance_def pause_def sealRep_kind)
open Contracts.Reply (cls Cls ClsStep advance_cls adv_nsm_cases adv_drawing_cases adv_sending_cases
  step_cases observe_shape)

set_option quotPrecheck false
local notation "Adv" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance

private def DocBound : Phase → Prop
  | .sending f _ => f.kind = 0x81 → f.body.size ≤ 12288
  | _ => True

private theorem other_kind {f : Frame} {next} (other : f.kind ≠ 0x81) :
    DocBound (.sending f next) := fun kind => (other kind).elim

private theorem doc_next {f next} (prov : SendProv f next) (kind : f.kind = 0x81) :
    ∃ sk, next = .load sk := by
  rcases prov with ⟨rfl, _⟩ | ⟨_, load⟩ | ⟨_, ready, _⟩ | ⟨_, _, _, reply, _⟩
  · contradiction
  · exact load
  · rw [sealReady_kind ready] at kind; contradiction
  · rw [sealRep_kind reply] at kind; contradiction

private theorem before_load {c} (transition : ClsStep c .load) : c = .load ∨ c = .attested := by
  cases transition <;> simp

private theorem advance_bound {s : Session} {input : Input} (prov : Prov s.phase)
    (old : DocBound s.phase) : DocBound (Adv s input).phase := by
  cases sent : (Adv s input).phase <;> try exact True.intro
  rename_i frame next
  intro kind
  have after := adv_prov (input := input) prov
  rw [sent] at after
  obtain ⟨sk, rfl⟩ := doc_next after kind
  have transition := advance_cls s input
  rw [sent] at transition
  have prior := before_load transition
  cases hp : s.phase <;> simp only [hp, cls, reduceCtorEq, or_self, or_false, false_or] at prior
  case drawing =>
    rcases adv_drawing_cases (input := input) hp with ⟨_, _, e⟩ | ⟨_, e⟩ | e <;> rw [sent] at e <;> cases e
  case nsm =>
    rcases adv_nsm_cases (input := input) hp with e | e | ⟨raw, doc, _, decoded, e⟩ <;> rw [sent] at e
    · cases e
    · cases e
    · cases e
      obtain ⟨body, response⟩ := Contracts.Wire.document_size decoded
      exact Nat.le_trans body response
  case load =>
    rw [advance_def, hp] at sent
    cases input <;> simp [pause_def, hp] at sent
  case sending g next =>
    rcases adv_sending_cases (input := input) hp with same | resume | stop
    · rw [sent] at same
      rw [← same] at old
      exact old kind
    · rw [sent] at resume
      rw [hp] at prov
      exact (SendProv.not_sending prov _ _ resume.symm).elim
    · rw [sent] at stop; cases stop

private theorem step_bound {s : Session} {input : Input} (prov : Prov s.phase)
    (old : DocBound s.phase) : DocBound (step s input).phase := by
  rcases step_cases s input with same | trunc | ⟨f, rest, rd, dispatch⟩
  · rw [same]; exact advance_bound prov old
  · rw [trunc]; trivial
  · cases hp : (step s input).phase <;> try exact True.intro
    rw [dispatch] at hp
    exact other_kind (by rw [dispatch_sending (t := {Adv s input with pending := rest}) rd f hp]; decide)

private theorem fold_bound (ins : List Input) {s : Session} (prov : Prov s.phase)
    (old : DocBound s.phase) : DocBound (ins.foldl step s).phase := by
  induction ins generalizing s with
  | nil => exact old
  | cons i rest ih => exact ih (prov_step prov) (step_bound prov old)

/-- The size limit follows from the reference monitor at any DOC send. -/
theorem doc_size_of_sending {h f next}
    (phase : (monAt installed h).session.phase = .sending f next) (kind : f.kind = 0x81) :
    f.body.size ≤ 12288 := by
  have all (h : List Edge) (a : Monitor) (prov : Prov a.session.phase) (old : DocBound a.session.phase) :
      DocBound (h.foldl (fun a e => {(observe installed a e) with pos := a.pos + 1}) a).session.phase := by
    induction h generalizing a with
    | nil => exact old
    | cons e tail ih =>
      obtain ⟨ins, eq, _⟩ := observe_shape a e
      apply ih
      · show Prov (observe installed a e).session.phase
        rw [eq]; exact prov_fold ins prov
      · show DocBound (observe installed a e).session.phase
        rw [eq]; exact fold_bound ins prov old
  have bounded : DocBound (monAt installed h).session.phase := all h {} True.intro True.intro
  rw [phase] at bounded
  exact bounded kind

end ProvableZdr.Gate.Proof.Sub.SealSite
