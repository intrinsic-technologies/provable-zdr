import ProvableZdr.Llama2c.MapWeights.ShiftedCursor
import ProvableZdr.Llama2c.CallLegs.AnnotatedSites

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng ScratchDepth.Interior Img

/-- The reached mapper cursor, the selected heap's receipt and the caller's
    frame at the same decision prefix. Expiries can change the native store. -/
structure MapperPoint {l : Launch} {row : KernelState}
    (F : CallerFrame l instrs (RowStop l .weights row))
    (ds : List Decision) (ns : List Nat) (H : HeapState)
    (source : Thread KernelData) (now : List Decision) (x : State image) : Prop where
  exhausted : (Ladder.trace Spec.P l.initial now).ending = .exhausted
  state : atPrefix l now = x.machine
  held : F.holds x
  agrees : Agrees instrs.lifting x
  running : ∃ actual, Running x l.tid actual ∧ Shifted source actual
  only : OnlyTask x.machine l.tid
  paid : MapperPops l ds now ns
  closed : heapCallsClosed l now
  history : ∃ fixed k, Receipts l now H fixed k

namespace MapperPoint
variable {l row} {F : CallerFrame l instrs (RowStop l .weights row)}
  {ds ns H source target now x}

private theorem outsideBack :
    (0 :: Linux.Decode.tableVals Fn.memory_map_weights.fn.code.offsets).all
      (fun k => decide (place_memory_map_weights.base + BitVec.ofNat 64 k ≠ Cut.weightsBack.pc)) = true := by
  decide +kernel

theorem beforeBack {x : State image} {t} (ag : Agrees instrs.lifting x)
    (run : Running x l.tid t) (fn : t.fn = "memory_map_weights") :
    ¬ RowStop l .weights row x.machine := by
  obtain ⟨e,found,pc⟩ := (running_relation ag run).boundary.rip
  rw [fn] at found
  have linked : image.entry "memory_map_weights" = some ⟨Fn.memory_map_weights.fn,place_memory_map_weights⟩ := rfl
  cases Option.some.inj (found.symm.trans linked)
  have ne := of_decide_eq_true (List.all_eq_true.mp outsideBack _ (List.mem_cons.mpr
    (Linux.Decode.get_mem_vals Fn.memory_map_weights.fn.code.offsets
      (Fn.memory_map_weights.fn.code.firsts.get t.label + t.index))))
  exact fun back => ne (pc.symm.trans back.1.1.1.rip)

theorem facts (h : MapperPoint F ds ns H source now x) (fn : source.fn = "memory_map_weights") :
    SiteFacts l now := by
  obtain ⟨_,run,_,_,rfl⟩ := h.running
  exact MallocReach.ordinarySites (mapperCursorOrdinary h.state h.agrees run fn)

private theorem advance {y u t t' d} (h : MapperPoint F ds ns H source now x)
    (run : Running x l.tid t) (fn : t.fn = "memory_map_weights")
    (go : (linuxUserVM image instrs.knows).step x d = .next y [])
    (ag : Agrees instrs.lifting y) (next : Running y l.tid t') (shift : Shifted u t')
    (alone : OnlyTask y.machine l.tid) : MapperPoint F ds ns H u (now++[d]) y := by
  have ordinary := mapperCursorOrdinary h.state h.agrees run fn
  have gap : OrdinaryTravel.NoEntry l now (now++[d]) := by
    intro a lo _ lt
    obtain rfl := lo.eq_of_length_le (by simp at lt; omega)
    exact MallocReach.noPublic ordinary
  have between := OrdinaryTravel.noReturn gap (OrdinaryTravel.OutsideHeap.noCrossing h.closed)
  obtain ⟨fixed,k,history⟩ := h.history
  have accepted := (step_next go).1
  rw [←h.state] at accepted
  obtain ⟨ex,state⟩ := rowPrefixNext h.exhausted accepted
  exact ⟨ex,state,F.kept h.held (beforeBack h.agrees run fn) go,ag,⟨_,next,shift⟩,alone,
    h.paid.travel _ between,OrdinaryTravel.OutsideHeap.travel h.closed (List.prefix_append _ _) gap,
    fixed,k,history.travel _ between⟩

inductive Move (l : Launch) (F : CallerFrame l instrs (RowStop l .weights row))
    (ds : List Decision) (ns : List Nat) (H : HeapState) (source target : Thread KernelData)
    (now : List Decision) (x : State image) (d : Decision) : Prop where
  | reject (no : Engine.step Spec.P x.machine d = .reject)
  | schedule (same : d = .schedule l.tid) (go : (linuxUserVM image instrs.knows).step x d = .next x [])
      (point : MapperPoint F ds ns H source (now++[d]) x)
  | run {y} (go : (linuxUserVM image instrs.knows).step x d = .next y [])
      (point : MapperPoint F ds ns H target (now++[d]) y)
  | trigger {f a y} (kind : d = .trigger f a)
      (go : (linuxUserVM image instrs.knows).step x d = .next y [])
      (point : MapperPoint F ds ns H source (now++[d]) y)
      (endAt : ExpiryContinuation l (RowStop l .weights row) y.machine F.expiryBudget)

theorem move (h : MapperPoint F ds ns H source now x) (fn : source.fn = "memory_map_weights")
    (step : source.step image = .next target) (d : Decision) (passive : NoOutsidePipeActions d) : Move l F ds ns H source target now x d := by
  obtain ⟨t,run,shift⟩ := h.running
  have name : t.fn = "memory_map_weights" := by obtain ⟨_,_,rfl⟩ := shift; exact fn
  have localBody := Locality.cursor (running_relation h.agrees run).boundary name
  have loc : ExpiryLocal image.code source.cursor.body := by obtain ⟨_,_,rfl⟩ := shift; exact localBody
  obtain ⟨u,inst,shift'⟩ := shift.next loc step
  have environment {d} (ext : External d) : Move l F ds ns H source target now x d := by
    rcases F.quiet h.held ext with rejected | ⟨f,a,y,rfl,go,rest⟩
    · exact .reject rejected
    rcases h.agrees.trigger_every f a with rej | ⟨op,st,dl,tm,found,timer,armed,fired,_⟩
    · rw [rej] at go; contradiction
    rw [go] at fired
    cases fired
    have store := (running_relation h.agrees run).store
    have shifted := shift.afterTimer tm (by rw [store]; exact found) timer armed
    rw [store] at shifted
    exact .trigger rfl go (h.advance run name go (h.agrees.expired _ _ _ _) (run.expired _ _ _ _)
      shifted (onlyTask_expiredKernel h.only _ _ _ _)) rest
  rcases h.agrees.lone_running instrs run h.only inst d with reject | ⟨rfl,sched⟩ |
      ⟨i,y,rfl,go,runs,agree,alone,_⟩ | ⟨_,_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,_,rfl,_⟩ | ⟨id,rfl,never⟩
  · exact .reject (step_reject.mp reject)
  · exact .schedule rfl sched (h.advance run name sched h.agrees run shift h.only)
  · exact .run go (h.advance run name go agree runs shift' alone)
  · exact environment trivial
  · exact environment trivial
  · exact environment trivial
  · exact passive.elim

theorem productive (h : MapperPoint F ds ns H source now x) (fn : source.fn = "memory_map_weights")
    (step : source.step image = .next target) : Composition.Advance x.machine := by
  obtain ⟨t,run,shift⟩ := h.running
  have name : t.fn = "memory_map_weights" := by obtain ⟨_,_,rfl⟩ := shift; exact fn
  have loc := Locality.cursor (running_relation h.agrees run).boundary name
  have original : ExpiryLocal image.code source.cursor.body := by obtain ⟨_,_,rfl⟩ := shift; exact loc
  obtain ⟨_,inst,_⟩ := shift.next original step
  obtain ⟨_,go,_⟩ := instrs.run_step inst h.agrees run {}
  exact advanceOfProductive (step_next go).1 rfl

end MapperPoint
end ProvableZdr.Llama2c.MapWeights
