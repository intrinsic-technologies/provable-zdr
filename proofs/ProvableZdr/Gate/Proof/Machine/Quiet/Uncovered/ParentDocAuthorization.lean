import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReplyIndex
import ProvableZdr.Gate.Contracts.Reply.LoadKey

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate Pid1Entries.Reply Contracts.Reply
open Contracts.Attempt (advance_def pause_def sealRep_kind)

set_option quotPrecheck false
local notation "Adv" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance

private def DocFrom (raws : List ByteArray) : Phase → Prop
  | .sending f _ => f.kind = 0x81 → ∃ raw ∈ raws, document raw = some f.body
  | _ => True

private theorem other_kind {raws} {f : Frame} {next} (other : f.kind ≠ 0x81) :
    DocFrom raws (.sending f next) := fun kind => (other kind).elim

private theorem doc_next {f next} (prov : SendProv f next) (kind : f.kind = 0x81) :
    ∃ sk, next = .load sk := by
  rcases prov with ⟨rfl, _⟩ | ⟨_, load⟩ | ⟨_, ready, _⟩ | ⟨_, _, _, reply, _⟩
  · contradiction
  · exact load
  · rw [sealReady_kind ready] at kind; contradiction
  · rw [sealRep_kind reply] at kind; contradiction

private theorem before_load {c} (transition : ClsStep c .load) : c = .load ∨ c = .attested := by
  cases transition <;> simp

private theorem advance_origin {raws} {s : Session} {input : Input} (prov : Prov s.phase)
    (seen : ∀ raw, input = .nsm raw → raw ∈ raws) (old : DocFrom raws s.phase) : DocFrom raws (Adv s input).phase := by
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
    rcases adv_nsm_cases (input := input) hp with e | e | ⟨raw, doc, eq, decoded, e⟩ <;> rw [sent] at e
    · cases e
    · cases e
    · cases e
      exact ⟨raw,seen raw eq,decoded⟩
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

private theorem step_origin {raws} {s : Session} {input : Input} (prov : Prov s.phase)
    (seen : ∀ raw, input = .nsm raw → raw ∈ raws) (old : DocFrom raws s.phase) : DocFrom raws (step s input).phase := by
  rcases step_cases s input with same | trunc | ⟨f, rest, rd, dispatch⟩
  · rw [same]; exact advance_origin prov seen old
  · rw [trunc]; trivial
  · cases hp : (step s input).phase <;> try exact True.intro
    rw [dispatch] at hp
    exact other_kind (by rw [dispatch_sending (t := {Adv s input with pending := rest}) rd f hp]; decide)

private theorem fold_origin {raws} (ins : List Input) {s : Session} (prov : Prov s.phase)
    (seen : ∀ raw, .nsm raw ∈ ins → raw ∈ raws) (old : DocFrom raws s.phase) :
    DocFrom raws (ins.foldl step s).phase := by
  induction ins generalizing s with
  | nil => exact old
  | cons i rest ih =>
    apply ih (prov_step prov) (fun raw m => seen raw (List.mem_cons_of_mem _ m))
    exact step_origin prov (fun raw eq => seen raw (eq ▸ List.mem_cons_self)) old

private theorem origin {h : List Edge} : DocFrom (rxAt installed h).nsm (monAt installed h).session.phase := by
  let raws := (rxAt installed h).nsm
  have throughout (edges : List Edge) (a : Monitor)
      (incl : ∀ e ∈ edges, ∀ raw ∈ (installed.nsm.observe e).2, raw ∈ raws)
      (prov : Prov a.session.phase) (old : DocFrom raws a.session.phase) :
      DocFrom raws (edges.foldl (fun a e => {(observe installed a e) with pos := a.pos + 1}) a).session.phase := by
    induction edges generalizing a with
    | nil => exact old
    | cons e tail ih =>
      obtain ⟨ins,eq,_,_,_,fromEdge⟩ := observe_shape a e
      apply ih _ (fun x m => incl x (List.mem_cons_of_mem _ m))
      · show Prov (observe installed a e).session.phase
        rw [eq]; exact prov_fold ins prov
      · show DocFrom raws (observe installed a e).session.phase
        rw [eq]; exact fold_origin ins prov (fun raw m => incl e List.mem_cons_self raw (fromEdge raw m)) old
  exact throughout h {} (fun e member raw reply => List.mem_flatMap.mpr ⟨e,member,reply⟩) True.intro True.intro

/-- A DOC send contains the decoded body from the unique archived NSM response. -/
theorem isDoc_of_sending {h s w f next} (inv : Invariant installed h s w)
    (phase : (monAt installed h).session.phase = .sending f next) (kind : f.kind = 0x81) :
    IsDoc (rxAt installed h) f := by
  have prov := prov_monAt h
  rw [phase] at prov
  obtain ⟨key,rfl⟩ := doc_next prov kind
  have load : cls (cutMon h).session.phase = .load := by rw [show (cutMon h).session.phase = _ from phase]; rfl
  obtain ⟨pre,e,post,_,raw,_,split,response,_,_,_⟩ : Leaves h := by
    rcases leaveInv_all h with ⟨early,_⟩ | ⟨done,_⟩ | left
    · simp [Early,load] at early
    · rw [load] at done; contradiction
    · exact left
  have doc := origin (h := h)
  rw [phase] at doc
  obtain ⟨r,member,decoded⟩ := doc kind
  have one := nsm_replies_single split response inv.endpoint.nsm
  rw [one,List.mem_singleton] at member
  subst r
  exact ⟨raw,f.body,by rw [one]; rfl,decoded,by cases f; simp_all⟩

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
