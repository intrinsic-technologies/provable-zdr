import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxCross
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.MemcpyLeg
import ProvableZdr.Gate.Proof.Sub.Port.Leg.Core

/-! # Frame intervals

Generic facts about `CallSetup.FrameInterval`: it is functional in the body (`fi_unique`), it
composes (`fi_append`), keep-only stretches have no younger frames (`fi_keeps`), and after a push
the first return to the base depth is a pop (`fi_first_pop`). -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Tstr
open Spec Spec.Gate CallSetup

theorem fi_nil {a : List CallFrame} (iv : FrameInterval [] a) : a = [] := by
  generalize hb : ([] : List Edge) = b at iv
  cases iv with
  | start => rfl
  | keep _ _ => simp at hb
  | push _ _ => simp at hb
  | pop _ _ => simp at hb

/-- Induction from the right. -/
theorem snoc_induction {α : Type} {motive : List α → Prop} (nil : motive [])
    (snoc : ∀ xs x, motive xs → motive (xs ++ [x])) : ∀ l, motive l := by
  intro l
  rw [← List.reverse_reverse l]
  generalize l.reverse = r
  induction r with
  | nil => exact nil
  | cons x xs ih => simpa [List.reverse_cons] using snoc _ x ih

theorem fi_unique {body : List Edge} {a a' : List CallFrame} (iv : FrameInterval body a)
    (iv' : FrameInterval body a') : a = a' := by
  induction iv generalizing a' with
  | start => exact (fi_nil iv').symm
  | keep prev hk ih =>
    rcases Key.FrameInterval.snoc_inv iv' with ⟨p, _⟩ | ⟨_, _, _, _, hp⟩ | ⟨_, _, hp⟩
    · exact ih p
    · rw [hk] at hp; cases hp
    · rw [hk] at hp; cases hp
  | push prev hp ih =>
    rcases Key.FrameInterval.snoc_inv iv' with ⟨_, hk⟩ | ⟨g', a'', eq, p, hp'⟩ | ⟨_, _, hk⟩
    · rw [hp] at hk; cases hk
    · rw [hp] at hp'; cases hp'
      rw [eq, ih p]
    · rw [hp] at hk; cases hk
  | pop prev hp ih =>
    rcases Key.FrameInterval.snoc_inv iv' with ⟨_, hk⟩ | ⟨_, _, _, _, hk⟩ | ⟨g', p, _⟩
    · rw [hp] at hk; cases hk
    · rw [hp] at hk; cases hk
    · exact (List.cons.inj (ih p)).2

theorem fi_keeps : ∀ {front : List Edge}, (∀ z ∈ front, stackChange z = .keep) →
    FrameInterval front [] := by
  intro front
  refine snoc_induction (motive := fun front => (∀ z ∈ front, stackChange z = .keep) →
    FrameInterval front []) (fun _ => .start) ?_ front
  intro xs x ih keeps
  exact .keep (ih fun z mem => keeps z (List.mem_append_left _ mem))
    (keeps x (List.mem_append_right _ List.mem_cons_self))

/-- After a stretch `A` at depth `[g]`, the first return to the base depth is a pop. -/
theorem fi_first_pop {A : List Edge} {g : CallFrame} (hA : FrameInterval A [g]) {B : List Edge}
    (whole : FrameInterval (A ++ B) []) :
    ∃ mid e rest, B = mid ++ e :: rest ∧ FrameInterval mid [] ∧ FrameInterval (A ++ mid) [g] ∧
      stackChange e = .pop := by
  let Q : List Edge → Prop := fun B =>
    (∃ mid e rest, B = mid ++ e :: rest ∧ FrameInterval mid [] ∧ FrameInterval (A ++ mid) [g] ∧
      stackChange e = .pop) ∨ ∃ ab, FrameInterval B ab ∧ FrameInterval (A ++ B) (ab ++ [g])
  have key : ∀ B, (∃ a, FrameInterval (A ++ B) a) → Q B := by
    refine snoc_induction (motive := fun B => (∃ a, FrameInterval (A ++ B) a) → Q B)
      (fun _ => .inr ⟨[], .start, by simpa using hA⟩) ?_
    intro B e ih
    · intro ⟨a, ha⟩
      have ha' : FrameInterval ((A ++ B) ++ [e]) a := by simpa [List.append_assoc] using ha
      obtain ⟨a0, ha0⟩ := Key.FrameInterval.prefix' ha' (front := A ++ B) (back := [e]) rfl
      rcases ih ⟨a0, ha0⟩ with ⟨mid, e', rest, eq, m1, m2, pop⟩ | ⟨ab, hB, hAB⟩
      · exact .inl ⟨mid, e', rest ++ [e], by simp [eq], m1, m2, pop⟩
      · rcases Key.FrameInterval.snoc_inv ha' with ⟨_, hk⟩ | ⟨g2, _, _, _, hp⟩ | ⟨_, _, hp⟩
        · exact .inr ⟨ab, .keep hB hk, by simpa [List.append_assoc] using
            (FrameInterval.keep hAB hk : FrameInterval ((A ++ B) ++ [e]) _)⟩
        · exact .inr ⟨g2 :: ab, .push hB hp, by simpa [List.append_assoc] using
            (FrameInterval.push hAB hp : FrameInterval ((A ++ B) ++ [e]) _)⟩
        · cases ab with
          | nil => exact .inl ⟨B, e, [], rfl, hB, by simpa using hAB, hp⟩
          | cons x ys =>
            exact .inr ⟨ys, .pop hB hp, by simpa [List.append_assoc] using
              (FrameInterval.pop (hAB : FrameInterval (A ++ B) (x :: (ys ++ [g]))) hp :
                FrameInterval ((A ++ B) ++ [e]) _)⟩
  rcases key B ⟨[], whole⟩ with done | ⟨ab, _, hAB⟩
  · exact done
  · have := fi_unique whole hAB
    simp at this


/-- Remove a balanced prefix from a frame interval. -/
theorem fi_suffix {A : List Edge} (balanced : FrameInterval A []) (B : List Edge) :
    ∀ {a}, FrameInterval (A ++ B) a → FrameInterval B a := by
  refine snoc_induction (motive := fun B => ∀ {a}, FrameInterval (A ++ B) a → FrameInterval B a) ?_ ?_ B
  · intro a h
    rw [List.append_nil] at h
    cases fi_unique balanced h
    exact .start
  · intro xs x ih a h
    rw [← List.append_assoc] at h
    rcases Key.FrameInterval.snoc_inv h with ⟨p, keep⟩ | ⟨g, tail, rfl, p, push⟩ | ⟨g, p, pop⟩
    · exact .keep (ih p) keep
    · exact .push (ih p) push
    · exact .pop (ih p) pop

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Tstr
