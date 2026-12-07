import ProvableZdr.Llama2c.MapWeights.MapperSteps
import ProvableZdr.Llama2c.MapWeights.ReceiptBound
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MallocInterior

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Img

/-- No decoded instruction of the mapper starts at a public allocator or exit. -/
private theorem mapperOffsets :
    (0 :: Linux.Decode.tableVals Fn.memory_map_weights.fn.code.offsets).all
      (fun k => MallocReach.ordinaryPC (place_memory_map_weights.base + BitVec.ofNat 64 k)) = true := by
  decide +kernel

theorem mapperPCOrdinary {tid x t} (ag : Agrees instrs.lifting x)
    (run : Running x tid t) (fn : t.fn = "memory_map_weights") :
    MallocReach.ordinaryPC x.machine.RIP = true := by
  obtain ⟨e,found,pc⟩ := (Mallocng.ScratchDepth.Interior.running_relation ag run).boundary.rip
  rw [fn] at found
  have linked : image.entry "memory_map_weights" = some ⟨Fn.memory_map_weights.fn,place_memory_map_weights⟩ := rfl
  cases Option.some.inj (found.symm.trans linked)
  rw [pc]
  exact List.all_eq_true.mp mapperOffsets _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals _ _))

theorem mapperCursorOrdinary {l p x t}
    (state : atPrefix l p = x.machine) (ag : Agrees instrs.lifting x)
    (run : Running x l.tid t) (fn : t.fn = "memory_map_weights") :
    MallocReach.ordinaryPC (atPrefix l p).RIP = true :=
  state ▸ mapperPCOrdinary ag run fn

/-- Advance the paid prefix along one decision of the ordinary mapper span.
    Scheduling and timer expiry may repeat the source PC. -/
theorem mapperOrdinaryStep {l ds p ns x t} (d : Decision)
    (prior : MapperPops l ds p ns) (closed : heapCallsClosed l p)
    (state : atPrefix l p = x.machine) (ag : Agrees instrs.lifting x)
    (run : Running x l.tid t) (fn : t.fn = "memory_map_weights") :
    MapperPops l ds (p ++ [d]) ns ∧ heapCallsClosed l (p ++ [d]) ∧ SiteFacts l p := by
  have ordinary := mapperCursorOrdinary state ag run fn
  have gap : OrdinaryTravel.NoEntry l p (p ++ [d]) := by
    intro a lo _ lt
    obtain rfl := lo.eq_of_length_le (by simp at lt; omega)
    exact MallocReach.noPublic ordinary
  exact ⟨prior.travel _ (OrdinaryTravel.noReturn gap (OrdinaryTravel.OutsideHeap.noCrossing closed)),
    OrdinaryTravel.OutsideHeap.travel closed (List.prefix_append p [d]) gap,MallocReach.ordinarySites ordinary⟩

/-- Transport receipts along the supplied decisions. Each strict interior
    prefix has its own physical mapper cursor, including after timer expiry. -/
theorem mapperOrdinarySpan {l ds p ns} (turns : List Decision)
    (prior : MapperPops l ds p ns) (closed : heapCallsClosed l p)
    (cursor : ∀ q, p <+: q → q <+: p ++ turns → q.length < (p ++ turns).length →
      ∃ x t, atPrefix l q = x.machine ∧ Agrees instrs.lifting x ∧
        Running x l.tid t ∧ t.fn = "memory_map_weights") :
    MapperPops l ds (p ++ turns) ns ∧ heapCallsClosed l (p ++ turns) ∧
      ∀ q, p <+: q → q <+: p ++ turns → q.length < (p ++ turns).length → SiteFacts l q := by
  have ordinary (q : List Decision) (lo : p <+: q) (hi : q <+: p ++ turns)
      (lt : q.length < (p ++ turns).length) : MallocReach.ordinaryPC (atPrefix l q).RIP = true := by
    obtain ⟨x,t,state,ag,run,fn⟩ := cursor q lo hi lt
    exact mapperCursorOrdinary state ag run fn
  have gap : OrdinaryTravel.NoEntry l p (p ++ turns) := by
    intro q lo hi lt
    exact MallocReach.noPublic (ordinary q lo hi lt)
  exact ⟨prior.travel turns (OrdinaryTravel.noReturn gap (OrdinaryTravel.OutsideHeap.noCrossing closed)),
    OrdinaryTravel.OutsideHeap.travel closed (List.prefix_append p turns) gap,
    fun q lo hi lt => MallocReach.ordinarySites (ordinary q lo hi lt)⟩

/-- Realize the lifted span by hardware run decisions at the actual incoming
    prefix. The final thread may already be inside the next public malloc. -/
theorem mapperRunSpan {l ds p ns x t u n}
    (steps : StepsN image n t u)
    (body : ∀ {j v}, StepsN image j t v → j < n → v.fn = "memory_map_weights")
    (prior : MapperPops l ds p ns) (closed : heapCallsClosed l p)
    (live : (Ladder.trace Spec.P l.initial p).ending = .exhausted)
    (state : atPrefix l p = x.machine) (ag : Agrees instrs.lifting x) (run : Running x l.tid t) :
    ∃ y, let finish := p ++ List.replicate n (Decision.run {})
      (Ladder.trace Spec.P l.initial finish).ending = .exhausted ∧ atPrefix l finish = y.machine ∧
      Agrees instrs.lifting y ∧ Running y l.tid u ∧ MapperPops l ds finish ns ∧ heapCallsClosed l finish := by
  induction steps generalizing p x with
  | zero =>
    exact ⟨x,by simpa using And.intro live ⟨state,ag,run,prior,closed⟩⟩
  | @succ t v u k step rest ih =>
    have fn := body (.zero _) (Nat.zero_lt_succ _)
    obtain ⟨z,go,running,agrees⟩ := instrs.run_step step ag run {}
    obtain ⟨paid,shut,_⟩ := mapperOrdinaryStep (.run {}) prior closed state ag run fn
    have next := (step_next go).1
    rw [←state] at next
    obtain ⟨ex,at_⟩ := rowPrefixNext live next
    obtain ⟨y,done_⟩ := ih (fun path lt => body (.succ step path) (Nat.succ_lt_succ lt))
      paid shut ex at_ agrees running
    exact ⟨y,by simpa only [List.replicate_succ,List.append_assoc,List.singleton_append] using done_⟩

/-- Interpret the real block transfer and all preceding instructions from an
    indexed VM state. No per-instruction public-entry exclusions are needed. -/
theorem mapperRunBlock {l ds p ns x t u} {F : Func KernelData}
    (lookup : image.func t.fn = some F) (fn : t.fn = "memory_map_weights")
    (step : t.blockStep image = .next u)
    (prior : MapperPops l ds p ns) (closed : heapCallsClosed l p)
    (live : (Ladder.trace Spec.P l.initial p).ending = .exhausted)
    (state : atPrefix l p = x.machine) (ag : Agrees instrs.lifting x) (run : Running x l.tid t) :
    ∃ y, let finish := p ++ List.replicate (max 1 ((F.counts t.label).length-t.index)) (Decision.run {})
      (Ladder.trace Spec.P l.initial finish).ending = .exhausted ∧ atPrefix l finish = y.machine ∧
      Agrees instrs.lifting y ∧ Running y l.tid u ∧ MapperPops l ds finish ns ∧ heapCallsClosed l finish :=
  mapperRunSpan (StepsN.of_blockStep lookup step) (fun path lt => (blockPrefixFn lookup path lt).trans fn)
    prior closed live state ag run

end ProvableZdr.Llama2c.MapWeights
