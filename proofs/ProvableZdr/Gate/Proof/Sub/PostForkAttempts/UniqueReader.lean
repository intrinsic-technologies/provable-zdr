import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ReaderKey

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Pid1OpenSites Pid1FdSources.PipeLifetime

private theorem birthConflict {h s w pre o m z tail fd key id flags otherFd otherKey otherFlags}
    (inv : Invariant installed h s w) (cut : h = pre ++ o :: (m ++ z :: tail))
    (first : SlotBirth o fd key id flags) (keep : ∀ x ∈ m, ¬ Closed fd x)
    (second : SlotBirth z otherFd otherKey id otherFlags) : False := by
  obtain ⟨c,_,call,pid,created,_,_⟩ := second.evidence
  have nr : c.nr = 293 := by
    by_cases good : c.nr = 293
    · exact good
    · simp [createdPipe,good,guard,failure,Alternative.failure] at created
  obtain ⟨bs,f,_,bytes,actual,target⟩ := Marker.created_descriptor nr created
  rw [pid] at bytes actual
  obtain ⟨r,slot⟩ := slotOfFile actual target rfl
  exact (privconst% ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ReaderKey
    ProvableZdr.Gate.Proof.Sub.PostForkAttempts.notEarlier) inv cut first keep call pid created bytes slot.key

/-- Two live readable slots on a pipe refer to the same descriptor number. A
second allocation of its numeric ID would require the first pipe to be gone. -/
theorem uniqueReaderNumber {h s w a b ka kb id} (inv : Invariant installed h s w)
    (left : PipeSlot s a ka id 0) (right : PipeSlot s b kb id 0) : a = b := by
  obtain ⟨p,o,t,cut,first,keep⟩ := reachedSlotBirth inv left
  obtain ⟨q,z,u,split,second,held⟩ := reachedSlotBirth inv right
  rcases Nat.lt_trichotomy p.length q.length with lt | eq | gt
  · obtain ⟨m,_,same⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ReaderKey
      ProvableZdr.Gate.Proof.Sub.PostForkAttempts.orderedCuts) (cut.symm.trans split) lt
    exact (birthConflict inv (same ▸ cut) first (fun x mem => keep x (same ▸ List.mem_append_left _ mem)) second).elim
  · obtain ⟨_,same⟩ := (List.append_eq_append_iff_of_size_eq_left eq).mp (cut.symm.trans split)
    cases (List.cons.inj same).1
    obtain ⟨c,bs,call,_,_,bytes,fd,_⟩ := first.evidence
    obtain ⟨d,bs',obs,_,_,word,fd',_⟩ := second.evidence
    cases Option.some.inj (call.symm.trans obs)
    cases Option.some.inj (bytes.symm.trans word)
    exact (fd rfl).trans (fd' rfl).symm
  · obtain ⟨m,_,same⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ReaderKey
      ProvableZdr.Gate.Proof.Sub.PostForkAttempts.orderedCuts) (split.symm.trans cut) gt
    exact (birthConflict inv (same ▸ split) second (fun x mem => held x (same ▸ List.mem_append_left _ mem)) first).elim

/-- Every live pipe slot still has one of the two access modes returned by pipe2. -/
theorem slotModes {h s w fd key id st} (inv : Invariant installed h s w) (slot : PipeSlot s fd key id st) :
    st = 0 ∨ st = 1 := by
  obtain ⟨_,_,_,_,born,_⟩ := reachedSlotBirth inv slot
  obtain ⟨_,_,_,_,_,_,_,modes⟩ := born.evidence
  exact modes

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
