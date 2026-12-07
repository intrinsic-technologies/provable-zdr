import Lean
import ProvableZdr.Gate.Contracts.Wire.Sources

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof

local macro "claimNext" : term => pure <| Lean.mkIdent
  (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Statements `ProvableZdr.Spec.Gate.nextFrame)

local macro "unfoldNext " hyp:ident : tactic => do
  let n := Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Statements `ProvableZdr.Spec.Gate.nextFrame)
  `(tactic| unfold $n:ident at $hyp:ident ⊢)

private theorem next_append {phase tag frame rest} (xs ys : List Frame)
    (found : claimNext phase tag xs = some (frame,rest)) :
    claimNext phase tag (xs ++ ys) = some (frame,rest ++ ys) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.cons_append]
    unfoldNext found
    split at found <;> rename_i guard
    · contradiction
    · rw [ite_eq_right guard]
      split at found <;> rename_i matchTag
      · cases found
        rw [ite_eq_left matchTag]
      · rw [ite_eq_right matchTag]
        exact ih found

private theorem key_append {a b : Received} (draws : a.draws <+: b.draws) {k}
    (old : sk a = some k) : sk b = some k := by
  obtain ⟨ys,hy⟩ := draws
  unfold sk at old ⊢
  rw [← hy,List.take_append,List.takeWhile_append]
  split <;> rename_i cond
  · rw [← List.Sublist.eq_of_length (List.takeWhile_sublist _) cond,List.findSome?_append,old]
    rfl
  · exact old

private theorem received_sources {a b : Received} (frames : a.frames <+: b.frames)
    (draws : a.draws <+: b.draws) (responses : a.nsm <+: b.nsm) : SourcesExtend a b := by
  obtain ⟨ys,hy⟩ := frames
  obtain ⟨zs,hz⟩ := responses
  have head {raw} (old : a.nsm.head? = some raw) : b.nsm.head? = some raw := by
    rw [← hz,List.head?_append,old]
    rfl
  constructor
  · rintro f ⟨raw,doc,seen,decoded,rfl⟩
    exact ⟨raw,doc,head seen,decoded,rfl⟩
  · rintro k ⟨kw,rest,old⟩
    refine ⟨kw,rest ++ ys,?_⟩
    unfold loadKeys at old ⊢
    cases start : claimNext .attest 1 a.frames with
    | none => simp [start] at old
    | some atFrame =>
      obtain ⟨af,tail⟩ := atFrame
      cases secret : sk a with
      | none => simp [start,secret] at old
      | some key =>
        cases seen : a.nsm.head? with
        | none => simp [start,secret,seen] at old
        | some raw =>
          cases decoded : document raw with
          | none => simp [start,secret,seen,decoded] at old
          | some doc =>
            cases load : claimNext (.load key) 4 tail with
            | none => simp [start,secret,seen,decoded,load] at old
            | some result =>
              obtain ⟨lf,tail'⟩ := result
              cases opened : openLoad key lf.body with
              | none => simp [start,secret,seen,decoded,load,opened] at old
              | some pair =>
                obtain ⟨kw',keys⟩ := pair
                simp [start,secret,seen,decoded,load,opened] at old
                obtain ⟨rfl,rfl,rfl⟩ := old
                rw [← hy]
                simp [next_append _ ys start,key_append draws secret,head seen,decoded,next_append _ ys load,opened]

private theorem fold_bytes (xs : List ByteArray) (a : ByteArray) :
    xs.foldl (· ++ ·) a = a ++ xs.foldl (· ++ ·) .empty := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ByteArray.empty_append]
    rw [ih (a ++ x),ih x,ByteArray.append_assoc]

/-- Extending an actual trace preserves every parsed document and derived
load key, even if its old byte stream ended inside the next frame. -/
theorem packet_sources_extend (m : Model) (pre post : List Edge) :
    SourcesExtend (rxAt m pre) (rxAt m (pre ++ post)) := by
  apply received_sources
  · unfold rxAt received
    simp only [history,List.filterMap_append,List.foldl_append]
    have parsed (xs ys : List ByteArray) : records (xs.foldl (· ++ ·) .empty) <+:
        records (ys.foldl (· ++ ·) (xs.foldl (· ++ ·) .empty)) := by
      rw [fold_bytes ys (xs.foldl (· ++ ·) .empty)]
      exact records_prefix _ _
    exact parsed _ _
  · unfold rxAt received
    simp only [history,List.filterMap_append]
    apply List.prefix_append
  · unfold rxAt received
    simp only [history,List.flatMap_append]
    apply List.prefix_append

end ProvableZdr.Gate.Contracts.Wire
