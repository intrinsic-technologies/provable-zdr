import ProvableZdr.Llama2c.MapWeights.MapperPoint

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Img

namespace MapperPoint
variable {l row} {F : CallerFrame l instrs (RowStop l .weights row)} {ds ns H b}

private abbrev EndAt (last : Thread KernelData) : Prop :=
  ∀ {q y}, MapperPoint F ds ns H last q y → IndexedToCut l .weightsBack (RowStop l .weights row) q y.machine b

private theorem game {n first last} (steps : StepsN image n first last)
    (names : ∀ {j u}, StepsN image j first u → j < n → u.fn = "memory_map_weights")
    (endAt : EndAt (F:=F) (ds:=ds) (ns:=ns) (H:=H) (b:=b) last) (room : F.expiryBudget ≤ b)
    {q x} (h : MapperPoint F ds ns H first q x) : ToCut l (RowStop l .weights row) x.machine (b+n) := by
  induction steps generalizing q x with
  | zero => exact (endAt h).game
  | @succ t u v k step rest ih =>
    have fn := names (.zero _) (Nat.zero_lt_succ _)
    obtain ⟨_,running,_⟩ := h.running
    apply ToCut.turn (F.safe h.held) (h.productive fn step) (facts := StateFacts.of_running h.agrees running)
    intro d passive
    cases h.move fn step d passive with
    | reject rej => exact .inl (.inl rej)
    | schedule eq go _ => exact .inl (.inr ⟨l.tid,eq,(step_next go).1⟩)
    | run go next =>
      obtain ⟨_,run,_,_,rfl⟩ := h.running
      have before := beforeBack (row:=row) h.agrees run fn
      exact .inr ⟨_,(step_next go).1,F.observe h.held before go,
        ih (fun path lt => names (.succ step path) (Nat.succ_lt_succ lt)) endAt next⟩
    | trigger eq go _ expiry =>
      subst d
      exact .inr ⟨_,(step_next go).1,⟨by simp [Composition.callAt],by simp [Composition.decodeAt]⟩,
        expiry.toCut.weaken (Nat.le_trans room (Nat.le_add_right _ _))⟩

private theorem cover {n first last} (steps : StepsN image n first last)
    (names : ∀ {j u}, StepsN image j first u → j < n → u.fn = "memory_map_weights")
    (endAt : EndAt (F:=F) (ds:=ds) (ns:=ns) (H:=H) (b:=b) last)
    {q x} (h : MapperPoint F ds ns H first q x) : SitesFrom l .weightsBack q := by
  intro tail
  induction tail generalizing q x n first with
  | nil =>
    intro ex
    cases steps with
    | zero => exact (endAt h).sites [] ex
    | succ step rest => exact .inl (by simpa using h.facts (names (.zero _) (Nat.zero_lt_succ _)))
  | cons d tail ih =>
    intro ex
    cases steps with
    | zero => exact (endAt h).sites (d::tail) ex
    | @succ t u v k step rest =>
      have nextEx : (Ladder.trace Spec.P l.initial ((q++[d])++tail)).ending = .exhausted := by
        simpa only [List.append_assoc,List.singleton_append] using ex
      have fn := names (.zero _) (Nat.zero_lt_succ _)
      have more : SiteFacts l ((q++[d])++tail) ∨
          ∃ front suffix, tail = front++suffix ∧ SiteBoundary l .weightsBack ((q++[d])++front) := by
        cases h.move fn step d (passive_of_exhausted Spec.P l.initial _ nextEx d (by simp)) with
        | reject rej =>
          obtain ⟨_,_,ok,_⟩ := prefixSuccessor ex
          rw [h.state,rej] at ok
          contradiction
        | schedule _ _ point => exact ih (.succ step rest) names point nextEx
        | run _ point => exact ih rest (fun path lt => names (.succ step path) (Nat.succ_lt_succ lt)) point nextEx
        | trigger _ _ point _ => exact ih (.succ step rest) names point nextEx
      rcases more with facts | ⟨front,suffix,rfl,cut⟩
      · exact .inl (by simpa only [List.append_assoc,List.singleton_append] using facts)
      · exact .inr ⟨d::front,suffix,rfl,by simpa only [List.append_assoc,List.singleton_append] using cut⟩

/-- Replay all strict mapper prefixes up to the actual target cursor. The game
    uses the caller's bounded expiry continuation. Site coverage follows each
    scheduler and timer decision through to the target at its exact prefix. -/
theorem prepend {n first last q x} (h : MapperPoint F ds ns H first q x)
    (steps : StepsN image n first last)
    (names : ∀ {j u}, StepsN image j first u → j < n → u.fn = "memory_map_weights")
    (room : F.expiryBudget ≤ b)
    (endAt : ∀ {finish y}, MapperPoint F ds ns H last finish y →
      IndexedToCut l .weightsBack (RowStop l .weights row) finish y.machine b) :
    IndexedToCut l .weightsBack (RowStop l .weights row) q x.machine (b+n) :=
  ⟨game steps names endAt room h,cover steps names endAt h⟩

end MapperPoint
end ProvableZdr.Llama2c.MapWeights
