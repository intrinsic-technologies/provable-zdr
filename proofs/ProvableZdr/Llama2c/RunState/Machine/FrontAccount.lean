import ProvableZdr.Llama2c.RunState.Machine.ProperFront
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Account

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Composition.CallLegs Mallocng ScratchDepth.Interior

/-- Which public calls could have been entered strictly before this physical prefix. -/
def OnlyCallocSoFar (l : Launch) (entry now : List Decision) : Prop :=
  ∀ p, entry <+: p → p <+: now → p.length<now.length → OrdinaryTravel.HeapEntry l p →
    (atPrefix l p).RIP=0x406040

theorem OnlyCallocSoFar.start {l entry} : OnlyCallocSoFar l entry entry := by
  intro p low high len
  exact (Nat.not_lt_of_ge low.length_le len).elim

theorem OnlyCallocSoFar.next {l entry now d} (old : OnlyCallocSoFar l entry now)
    (atNow : OrdinaryTravel.HeapEntry l now → (atPrefix l now).RIP=0x406040) :
    OnlyCallocSoFar l entry (now++[d]) := by
  intro p low high len pub
  have before : p <+: now := List.prefix_of_prefix_length_le high (List.prefix_append _ _) (by
    simp only [List.length_append,List.length_singleton] at len;omega)
  by_cases same : p=now
  · subst p;exact atNow pub
  · exact old p low before (Nat.lt_of_le_of_ne before.length_le (fun e => same (before.eq_of_length_le (Nat.le_of_eq e.symm)))) pub

theorem allocatorPrefixAt {l entry start stack now x p}
    (whole : AllocatorInterior l instrs entry start stack now x) (lo : entry <+: p) (hi : p <+: now) :
    ∃ z, AllocatorInterior l instrs entry start stack p z := by
  induction whole with
  | entryState => obtain rfl := lo.eq_of_length_le hi.length_le;exact ⟨_,.entryState (by assumption) (by assumption)⟩
  | @step q a b d path before go ih =>
    by_cases small : p.length≤q.length
    · exact ih (List.prefix_of_prefix_length_le hi (List.prefix_append q [d]) small)
    · obtain rfl := hi.eq_of_length_le (by simp only [List.length_append,List.length_singleton];omega)
      exact ⟨_,path.step before go⟩

/-- No earlier outer calloc alias can pop before this nested entry. The new
    malloc receives the original heap and the bound for every alternative receipt. -/
theorem beforeFirstMalloc {l entry start stack now x t args k}
    (walk : Walked l entry start stack) (loc : CallocReach.certificate.InteriorPC l entry start stack)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (en : Thread.enterFn image "calloc" args k stack=some t)
    (inside : AllocatorInterior l instrs entry start stack now x)
    (proper : OnlyCallocSoFar l entry now) (closed : OrdinaryTravel.OutsideHeap l entry)
    (depth : AllocatorStackBound l instrs entry start stack) (room : (reg (atPrefix l entry) .rsp).toNat+8<2^64) :
    ∃ suffix, now=entry++suffix ∧ NoReturn l entry suffix := by
  have span : entry<+:now := by
    clear proper
    induction inside with
    | entryState => exact List.prefix_refl _
    | step _ _ _ ih => exact ih.trans (List.prefix_append _ _)
  obtain ⟨turns,rfl⟩ := span
  refine ⟨turns,rfl,?_⟩

  apply Llama2c.Main.BuildTokenizerSampler.noReturnOfMain closed
  intro e stop lo atS hi strict pub
  have before : e <+: entry++turns := atS.trans hi
  have lt : e.length<(entry++turns).length := Nat.lt_of_lt_of_le strict hi.length_le
  obtain ⟨z,atE⟩ := allocatorPrefixAt inside lo before
  have eqn := (EntryEdges.callocIdentity walk loc ag run only en atE (proper e lo before lt pub)).2 .rsp
  obtain ⟨z',endS⟩ := allocatorPrefixAt inside (lo.trans atS) hi
  have maxSP := depth endS
  rw [eqn]
  intro same
  rw [same,BitVec.toNat_add] at maxSP
  change ((reg (atPrefix l entry) .rsp).toNat+8)%2^64≤_ at maxSP
  rw [Nat.mod_eq_of_lt room] at maxSP
  omega

end ProvableZdr.Llama2c.RunState.Machine
