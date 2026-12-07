import ProvableZdr.Llama2c.Main.BuildTransformer.TransformerSaved
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Carry

namespace ProvableZdr.Llama2c.Composition.TransformerEnter
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c Concrete Llama2c.Main CallLegs

set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

/-- The colder allocator state at the reader retains the same physical auxv,
    including its AT_RANDOM words and its separation from every heap region. -/
private theorem readerAuxv {l ds H s} (slot : Llama2c.ReadCheckpoint.CheckpointSlot l ds H s)
    (cold : H.ctx.initDone = 0) :
    Readable s.external 0x417368 8 ∧ Auxv s H (memLoad s.external 0x417368 64) := by
  obtain ⟨rd,aux,short,words,random,separate⟩ := slot.locals.heap.auxv cold
  refine ⟨rd,aux,short,words,random,?_⟩
  intro r member
  apply separate
  change r ∈ _ :: (0x4180ac,4) :: (Mallocng.ctxAddr,Mallocng.ctxSize) :: H.regions.map Mallocng.Region.range
  simp only [List.mem_cons] at member ⊢
  rcases member with ctx | errno | region
  · exact Or.inr (Or.inr (Or.inl ctx))
  · exact Or.inr (Or.inl errno)
  · exact Or.inr (Or.inr (Or.inr region))

/-- An actual reader-entry machine carries main's physical frame and the
    same heap history. Only the three pushed words and timer state may differ. -/
theorem handoff {l ds turns H c m} {x : State Img.image} {G : Image.Instrs engineMachine Img.image}
    (source : CutState l .parsed ds H) (at_ : At l .parsed (atPrefix l ds))
    (history : ReturnStores (atPrefix l ds).external m) (span : OutsidePrefix l ds turns)
    (reached : atPrefix l (ds++turns) = x.machine)
    (agree : Agrees G.lifting x) (run : Running x l.tid (after c))
    (args : LegPlans.Arguments .transformer (argsOf (ThreadContext.capture (atPrefix l ds))) m c)
    (mx : Musl.Fmt.MxDefault ((Calls.Transformer.readArgs c.args)[39].get 32))
    (safe : Spec.Llama2c.Safe l.initial x.machine l.tid l.ports)
    (kernel : KernelFacts l x.machine) : SiteBoundary l .checkpoint (ds++turns) := by
  let s := {atPrefix l ds with external := m}
  have slot : ParsedSlot l ds H s := retime source.extra history
  have resources := history.resources (t:=s) (ReturnStores.Resources.atCut source at_ (by decide))
  have entry := readerEntry (retimedLayout at_.2.1 history) slot args
  have extra := checkpointSlot slot resources.files entry mx span G agree run
  have kept : KeptBytes s.external x.machine.external (writes (reg s .rsp)) :=
    (runningAt agree run).1 ▸ entry.stores
  have stat := staticLoadKept (t := x.machine) slot.toMainLocalsMem kept
  obtain ⟨b,changed⟩ := kept.eq
  have same : x.machine.external = {s.external with backing := x.machine.external.backing} := by
    rw [changed]
  have files := BuildTokenizerSampler.streamsOnMain resources.files slot.noFiles same stat
  have stop := resources.shutdown
  have reads : ExitReads x.machine.external :=
    ⟨⟨kept.readable stop.fini.1,(stat _ _ (by decide)).trans stop.fini.2⟩,
     ⟨kept.readable stop.weak.1,(stat _ _ (by decide)).trans stop.weak.2⟩,
     ⟨kept.readable stop.lock.1,(stat _ _ (by decide)).trans stop.lock.2⟩,
     kept.readable stop.tid,kept.readable stop.flag⟩
  have tid := (stat 0x4180a8 32 (by decide)).trans resources.tid
  obtain ⟨e,found,address⟩ := (runningAt agree run).2.rip
  obtain ⟨_,_,_,_,linked⟩ := Cut.checkpoint.linkedBlock
  have pc : x.machine.RIP=Cut.checkpoint.pc :=
    address.trans (Option.some.inj ((Image.blockAddr_of_entry found 0).symm.trans linked))
  have reentry := Reentry.ofRunning G rfl agree run .checkpoint pc
  obtain ⟨saved,layout⟩ := savedAtReader source.saved history slot args entry agree run reached
  obtain ⟨fixed,k,receipts⟩ := source.heap.history
  have paid := receipts.travel turns (OrdinaryTravel.noReturn span.noEntry source.closed.noCrossing)
  have inv := extra.locals.heap.inv
  have aux := readerAuxv extra
  have current := run.current
  have user := run.user
  rw [←reached] at inv aux files kernel reentry extra reads tid pc safe current user
  have cut : CutState l .checkpoint (ds++turns) H := ⟨source.launch,
    ⟨inv,source.heap.base,fixed,k,paid⟩,source.closed.travel ⟨turns,rfl⟩ span.noEntry,source.budget,
    files,kernel,reentry,saved,reads,fun _ => tid,fun _ => aux,extra⟩
  exact ⟨⟨⟨⟨⟨ds++turns,span.exhausted,rfl⟩,current,user,pc⟩,layout,safe⟩,
    ⟨ds++turns,H,span.exhausted,rfl,cut⟩,files.endpoints,files.budget⟩,H,cut⟩

end ProvableZdr.Llama2c.Composition.TransformerEnter
