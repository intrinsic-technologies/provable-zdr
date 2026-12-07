import ProvableZdr.Gate.Contracts.Reply.LoadKey

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedModelProof
open Spec Spec.Gate Contracts.Reply

/-- Copy of the comparison of monitor cuts in Reply.load_key_link_of. Here the
common key is the one observed by this monitor, regardless of the received key. -/
private theorem oneWitness {h : List Edge} (leaves : Leaves h) :
    ∃ key, ∀ other, Wit h other → key = other := by
  obtain ⟨pre,e,post,sk,raw,doc,split,_,_,before,after⟩ := leaves
  refine ⟨sk,?_⟩
  rintro sk' ⟨pre',tail,split',held⟩
  have earlyPre : Early (cutMon pre).session.phase := by rw [before]; exact .inr rfl
  have lateAfter : ¬ Early (cutMon (pre ++ [e])).session.phase := by
    rw [after]; simp [Early, cls]
  rw [split] at split'
  rcases List.append_eq_append_iff.mp split'.symm with ⟨a', hpre, _⟩ | ⟨c', hpre', hc⟩
  · -- An early cut: its key is the NSM key, kept until the reply edge.
    subst hpre
    have early' := early_before a' earlyPre
    have b : base (cutMon pre').session.phase = .nsm sk' := by
      rcases held with k | b
      · rw [early_keyOf early'] at k; cases k
      · exact b
    have := cuts_nsm a' b earlyPre
    rw [before] at this
    cases this; rfl
  · cases c' with
    | nil =>
      simp at hpre'; subst hpre'
      have b : base (cutMon pre').session.phase = .nsm sk' := by
        rcases held with k | b
        · rw [early_keyOf earlyPre] at k; cases k
        · exact b
      rw [before] at b; cases b; rfl
    | cons x c'' =>
      simp only [List.cons_append, List.cons.injEq] at hc
      obtain ⟨hx, _⟩ := hc
      subst hx
      have hp : pre' = (pre ++ [e]) ++ c'' := by simp [hpre']
      subst hp
      have late := cuts_late c'' lateAfter
      have k : keyOf (cutMon ((pre ++ [e]) ++ c'')).session.phase = some sk' := by
        rcases held with k | b
        · exact k
        · exact absurd (.inr (cls_of_base_nsm b)) late
      have := cuts_key_back c'' lateAfter k
      rw [after] at this
      simp [keyOf] at this
      exact this

private theorem keyAtOrdered {h tail : List Edge} {a b}
    (firstKey : KeyAt (cutMon h).session a) (lastKey : KeyAt (cutMon (h ++ tail)).session b) : a = b := by
  rcases lastKey with k | nsm
  · have late := cls_of_keyOf k
    obtain ⟨key,unique⟩ := oneWitness (h := h ++ tail) (by
      rcases leaveInv_all (h ++ tail) with ⟨first | second,_⟩ | ⟨done_,_⟩ | crossed
      · rw [late] at first; cases first
      · rw [late] at second; cases second
      · rw [late] at done_; cases done_
      · exact crossed)
    exact (unique a ⟨h,tail,rfl,firstKey⟩).symm.trans
      (unique b ⟨h ++ tail,[],by simp,.inl k⟩)
  · have early : Early (cutMon (h ++ tail)).session.phase := .inr (cls_of_base_nsm nsm)
    rcases firstKey with key | earlier
    · rw [early_keyOf (early_before tail early)] at key; cases key
    · exact Phase.nsm.inj ((cuts_nsm tail earlier early).symm.trans nsm)

/-- Every monitor-local LOAD witness in one stream names the same secret, including
prefixes with no recorded attempt. -/
theorem witnessUnique {h a b} (firstKey : Wit h a) (secondKey : Wit h b) : a = b := by
  obtain ⟨p,tail,hp,atP⟩ := firstKey
  obtain ⟨q,rest,hq,atQ⟩ := secondKey
  rcases List.append_eq_append_iff.mp (hp.symm.trans hq) with ⟨more,eq,_⟩ | ⟨more,eq,_⟩
  · rw [eq] at atQ
    exact keyAtOrdered atP atQ
  · rw [eq] at atP
    exact (keyAtOrdered atQ atP).symm

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedModelProof
