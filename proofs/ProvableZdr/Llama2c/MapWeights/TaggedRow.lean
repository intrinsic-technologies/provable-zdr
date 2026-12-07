import ProvableZdr.Llama2c.MapWeights.TaggedChain
import ProvableZdr.Llama2c.MapWeights.Row
import ProvableZdr.Llama2c.MapWeights.EntryReady
import ProvableZdr.Llama2c.MapWeights.Prologue
import ProvableZdr.Llama2c.CallLegs.LinkedReentry
import ProvableZdr.Llama2c.MapWeights.Initial
import ProvableZdr.Llama2c.MapWeights.MallocCursor

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng ScratchDepth Interior Img Img.Fn.memory_map_weights

/-- The reader's lifted frame under the mapper. -/
abbrev mapperStack : List (Frame KernelData) := Llama2c.ReadCheckpoint.frames 22 0x4020d8 []

private theorem mapperStackOk : Img.instrs.lifting.StackOk "memory_map_weights" mapperStack := by
  have mapperEntry : Img.image.entry "memory_map_weights" =
      some ⟨Img.Fn.memory_map_weights.fn,Img.place_memory_map_weights⟩ := rfl
  have readerEntry : Img.image.entry "read_checkpoint" =
      some ⟨Img.Fn.read_checkpoint.fn,Img.place_read_checkpoint⟩ := rfl
  exact ⟨_,mapperEntry,.call readerEntry rfl (by decide +kernel) (.nil (by decide +kernel))⟩

/-- The whole ordinary budget of the mapper from its entry, before armed timers. -/
noncomputable def mapperBudget (l : Launch) : Nat :=
  ChainWith.siteCostWith l 9 (ChainWith.embeddingCostWith l (mapperReserve l)) + 24

/-- The row's expiry cap: the ordinary budget and every armed launch timer. -/
noncomputable def mapperCap (l : Launch) : Nat := mapperBudget l + armedCount l.initial.external

/-- The prologue through block 2 runs inside the mapper. -/
private theorem prologueSteps {p} (r : Ready p) (task : CallsTaskEntry p.outer.mem p.tid) (s : Frames) :
    ∃ v m, MapperSteps 24 (block 0 (b0 π) p.outer.args p.outer.mem s) (block 2 (b2 π) v m s) ∧ AtTokens p v m := by
  obtain ⟨v0,⟨j,hj,first⟩,started⟩ := enterBody r s
  have len0 : 12 ≤ max 1 (((ir π).counts 0).length-0) := by decide
  have front : MapperSteps 12 (block 0 (b0 π) p.outer.args p.outer.mem s) _ :=
    MapperSteps.ofBlockPrefix lookup rfl first hj (Nat.le_trans hj len0)
  obtain ⟨w,⟨k,hk,second⟩,counts⟩ := Prologue.counts v0 _ s (firstGeometry r started)
  have len1 : 12 ≤ max 1 (((ir π).counts 1).length-0) := by decide
  have back : MapperSteps 12 _ (block 2 (b2 π) w (Prologue.setupStore v0 (Prologue.locals p.outer)) s) :=
    MapperSteps.ofBlockPrefix lookup rfl second hk (Nat.le_trans hk len1)
  exact ⟨w,_,front.trans back,atTokensOfCounts r task started counts
    (counts.cursor.trans (started.cursor.trans r.currentMap)) (counts.weights.trans started.weights)⟩

/-- The reader's terminal callback for every weights cut. This is the only
    input of the row; it is supplied by `terminalBackAtWeights`. -/
abbrev WeightsBack (l : Launch) : Prop :=
  ∀ ds H, CutState l .weights ds H → At l .weights (atPrefix l ds) →
    TerminalBackAt l (physicalPlan l (atPrefix l ds) H).withEndpointRanges ds []

/-- At the weights cut: the native entry, its caller frame built from the
    tagged rank, and the indexed continuation of the same physical walk. -/
theorem weightsWalk {l : Launch} (back : WeightsBack l) (ds : List Decision) (H : HeapState)
    (cut : CutState l .weights ds H) (here : Here carry l .weights (atPrefix l ds))
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted) :
    ∃ (p : Plan) (stack : Frames) (F : CallerFrame l Img.instrs (RowStop l .weights (atPrefix l ds)))
      (x : State Img.image), p.outer.mem = (atPrefix l ds).external ∧ Ready p ∧
      TaskAlone (atPrefix l ds).external l.tid ∧ F.expiryBudget ≤ mapperCap l ∧ x.machine = atPrefix l ds ∧
      F.holds x ∧ Agrees Img.instrs.lifting x ∧
      (∀ t, Thread.enterFn Img.image "memory_map_weights" p.outer.args (atPrefix l ds).external stack = some t →
        Running x l.tid t) ∧
      IndexedToCut l .weightsBack (RowStop l .weights (atPrefix l ds)) ds x.machine (mapperCap l) := by
  let s := atPrefix l ds
  let p := (physicalPlan l s H).withEndpointRanges
  let stop := RowStop l .weights s
  have r : Ready p := readyAtWeights cut here.1
  have tid : p.tid = l.tid := rfl
  have env : p.env = heapEnv l := rfl
  obtain ⟨rsp,_,_,_⟩ := planPointers cut
  have outer : p.outer.rsp = reg s .rsp := rsp
  have memory : p.outer.mem = s.external := rfl
  have saved : p.outer.ret = 0x4020d8 := by
    change memLoad s.external p.outer.rsp 64 = _
    rw [outer]
    exact mapperSavedReturn cut here.1
  obtain ⟨t,placed,ag,run,only⟩ := enterCut here Img.instrs mapperStack mapperStackOk
    (by intro r member; simp [mapperStack] at member)
  have entered : Thread.enterFn Img.image "memory_map_weights" p.outer.args s.external mapperStack = some t := by
    rw [Thread.enterFn_of_func lookup]
    exact placed
  cases Option.some.inj ((Prologue.enter p.outer mapperStack).symm.trans entered)
  let x := launchThread Img.image s l.tid (some (block 0 (b0 π) p.outer.args p.outer.mem mapperStack))
  have task : CallsTaskEntry p.outer.mem p.tid := ⟨here.1.1.current,only⟩
  obtain ⟨v,m,prologue,at_⟩ := prologueSteps r task mapperStack
  have phys₀ : MapperPhysical l s := MapperPhysical.atCut cut here
  have paid₀ : PaidSpan l ds [] p.initial ds := PaidSpan.ofHeap cut.heap (.start ds) cut.closed
  have point : RankCursor l (PaidFacts l (MapperPhysical.atPrefix l) ds [] p.initial)
      (block 0 (b0 π) p.outer.args p.outer.mem mapperStack) ds x :=
    ⟨ex,rfl,⟨phys₀,paid₀⟩,ag,⟨_,run,.start _⟩,only⟩
  have terminal := back ds H cut here.1
  have faults : ∀ {q x}, MapperPhysical.atPrefix l q x → FaultExit.StoreInputs l (mapperReserve l) x :=
    fun src => ⟨src.fault.quiet,src.fault.process,src.fault.sockets,Nat.add_le_add_left src.fault.armed 5⟩
  let chain : ChainWith l p (MapperPhysical.atPrefix l) (mapperReserve l) :=
    ⟨MapperPhysical.rankFrame l,r,tid,env,faults⟩
  let tagged : ChainWithT l p (MapperPhysical.atPrefix l) (mapperReserve l) := ⟨chain,RowPhysFrom.mapper l⟩
  have rank : TaggedRank l stop x.machine (mapperBudget l) :=
    tagged.frame.spanT tagged.phys prologue
      (tagged.fromTokensT (rankedMallocAtCutT r tid env cut outer memory) saved at_ terminal.rankedT) point
  have sites : SitesFrom l .weightsBack ds :=
    (chain.frame.span prologue
      (chain.fromTokens (rankedMallocAtCut r tid env cut outer memory) saved at_ terminal.ranked) point).sites
  have armed : armedCount s.external ≤ armedCount l.initial.external := cut.kernel.armedBound
  have same : armedCount x.machine.external = armedCount s.external := rfl
  refine ⟨p,mapperStack,taggedFrame l Img.instrs stop (mapperCap l),x,rfl,r,only,Nat.le_refl _,rfl,?_,ag,?_,?_⟩
  · obtain ⟨J,n,live,cap⟩ := rank
    exact ⟨ag,phys₀.rowPhys here.1.1.user,J,n,live,by unfold mapperCap; omega⟩
  · intro u enter
    cases Option.some.inj (entered.symm.trans enter)
    exact run
  · exact ⟨rank.continuation.toCut.weaken (by unfold mapperCap; omega),sites⟩

/-- `memory_map_weights` and its interval of heap and exit sites, given the
    reader's terminal callback. -/
theorem weightsRow {l : Launch} (back : WeightsBack l) :
    NativeCallAt carry l .weights ∧ SiteInterval l .weights (some .weightsBack) :=
  rowOfIndexedWalk (mapperCap l) (fun ds H cut here ex => weightsWalk back ds H cut here ex)

end ProvableZdr.Llama2c.MapWeights
