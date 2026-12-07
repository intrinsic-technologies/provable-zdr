import ProvableZdr.Llama2c.Game.SiteIntervals
import ProvableZdr.Llama2c.Main.BuildTransformer.Prefix

namespace ProvableZdr.Llama2c.Composition.CallLegs

open LinuxUser LinuxUserPrelude ProvableZdr.Spec ProvableZdr.Spec.Llama2c Concrete

/-- The user-mode wrapper instructions leave every frozen safety observation unchanged
    whenever the kernel store is the same. -/
theorem safeOfStore {l : Launch} {s t : KernelState} (store : t.external = s.external)
    (safe : Safe l.initial s l.tid l.ports) : Safe l.initial t l.tid l.ports := by
  obtain ⟨completions, files, opened, mapped, ttys, bounded⟩ := safe
  constructor
  · simpa only [NoHiddenCompletions, store] using completions
  · simpa only [LinuxUserPrelude.FileSystemUnchanged, store] using files
  · simpa only [descriptorFile?, store] using opened
  · simpa only [MappedOnly, store] using mapped
  · simpa only [LinuxUserPrelude.ttyWritten, store] using ttys
  · simpa only [pipeBytes, store] using bounded

theorem pipesOfStore {l : Launch} {s t : KernelState} (store : t.external = s.external)
    (pipes : PipeFrame l s) : PipeFrame l t := by
  obtain ⟨stdin, stdout, stderr, identities, source, closed, sink, reader⟩ := pipes
  constructor <;> simp only [descriptorFile?, descriptionId?, store] <;> assumption

theorem chargeOfStore {l : Launch} {s t : KernelState} (store : t.external = s.external)
    (paid : CutCharge l s) : CutCharge l t := by
  simpa only [CutCharge, pipeBytes, stdoutPending, stderrPending, filePending, store] using paid

theorem stdioOfStore {l : Launch} {s t : KernelState} {H : Mallocng.HeapState} (store : t.external = s.external) (files : StdioInv l s H) :
    StdioInv l t H := by
  obtain ⟨stdin, stdout, stderr, refs, threads, locks, listLock, head, slots, input, eof, endpoints, budget, noFiles, rodata, got⟩ := files
  constructor
  all_goals first | exact pipesOfStore store endpoints | exact chargeOfStore store budget |
    (simp only [pipeBytes, store] at *; assumption)

theorem kernelStoreOfStore {s t : KernelState} (store : t.external = s.external) (kernel : KernelStore s) :
    KernelStore t := by
  obtain ⟨kvm, handler, space, process, allocatedFiles, allocatedMappings, filesApart⟩ := kernel
  constructor <;> rw [store] <;> assumption

theorem kernelFactsOfStore {l : Launch} {s t : KernelState}
    (store : t.external = s.external) (facts : KernelFacts l s) : KernelFacts l t :=
  facts.of_store store

/-- An ordinary user-mode interval keeps the heap census and receipts, including closure
    of every earlier public heap call, on its actual decision prefix. -/
theorem cutOfOutsideStore {l a b ds turns H} (source : CutState l a ds H) (fromMain : a ≠ .elf)
    (ordinary : OutsidePrefix l ds turns)
    (store : (atPrefix l (ds ++ turns)).external = (atPrefix l ds).external)
    (budget : BudgetAt l b H) (reentry : Reentry (atPrefix l (ds ++ turns)))
    (saved : Saved l b (ds ++ turns))
    (extra : CutExtra b l (ds ++ turns) H (atPrefix l (ds ++ turns))) :
    CutState l b (ds ++ turns) H := by
  obtain ⟨fixed, k, receipts⟩ := source.heap.history
  have paid := receipts.travel turns (OrdinaryTravel.noReturn ordinary.noEntry source.closed.noCrossing)
  have closed := source.closed.travel ⟨turns, rfl⟩ ordinary.noEntry
  refine ⟨source.launch, ⟨?_, source.heap.base, fixed, k, paid⟩, closed, budget,
    stdioOfStore store source.files, kernelFactsOfStore store source.kernel, reentry, saved,
    ?_, ?_, ?_, extra⟩
  · simpa only [store] using source.heap.inv
  · simpa only [store] using source.shutdown
  · intro _
    simpa only [store] using source.tid fromMain
  · intro _ init
    simpa only [Auxv, store] using source.auxv fromMain init

/-- The cut uses the same prefix for reachability, heap history and the caller's words. -/
theorem boundaryOfStore {l a b ds turns H} (source : CutState l a ds H)
    (atSource : At l a (atPrefix l ds)) (fromMain : a ≠ .elf)
    (ordinary : OutsidePrefix l ds turns)
    (store : (atPrefix l (ds ++ turns)).external = (atPrefix l ds).external)
    (rip : (atPrefix l (ds ++ turns)).RIP = b.pc)
    (layout : b.layout l (atPrefix l (ds ++ turns))) (budget : BudgetAt l b H)
    (reentry : Reentry (atPrefix l (ds ++ turns))) (saved : Saved l b (ds ++ turns))
    (extra : CutExtra b l (ds ++ turns) H (atPrefix l (ds ++ turns))) :
    SiteBoundary l b (ds ++ turns) := by
  have cut := cutOfOutsideStore source fromMain ordinary store budget reentry saved extra
  have herePC : AtPC l (atPrefix l (ds ++ turns)) b.pc :=
    ⟨⟨ds ++ turns, ordinary.exhausted, rfl⟩, by simpa only [store] using atSource.1.current,
      by simpa only [store] using atSource.1.user, rip⟩
  refine ⟨?_, H, cut⟩
  exact ⟨⟨herePC, layout, safeOfStore store atSource.2.2⟩,
    ⟨ds ++ turns, H, ordinary.exhausted, rfl, cut⟩, cut.files.endpoints, cut.files.budget⟩

theorem cutOfStore {l a b ds turns H} (source : CutState l a ds H) (fromMain : a ≠ .elf)
    (ordinary : OrdinaryTravel.OrdinaryRun l ds turns)
    (store : (atPrefix l (ds ++ turns)).external = (atPrefix l ds).external)
    (budget : BudgetAt l b H) (reentry : Reentry (atPrefix l (ds ++ turns)))
    (saved : Saved l b (ds ++ turns))
    (extra : CutExtra b l (ds ++ turns) H (atPrefix l (ds ++ turns))) :
    CutState l b (ds ++ turns) H := by
  exact cutOfOutsideStore source fromMain (OutsidePrefix.ofOrdinary ordinary) store budget reentry saved extra

theorem hereOfStore {l a b ds turns H} (source : CutState l a ds H)
    (atSource : At l a (atPrefix l ds)) (fromMain : a ≠ .elf)
    (ordinary : OrdinaryTravel.OrdinaryRun l ds turns)
    (store : (atPrefix l (ds ++ turns)).external = (atPrefix l ds).external)
    (rip : (atPrefix l (ds ++ turns)).RIP = b.pc)
    (layout : b.layout l (atPrefix l (ds ++ turns))) (budget : BudgetAt l b H)
    (reentry : Reentry (atPrefix l (ds ++ turns))) (saved : Saved l b (ds ++ turns))
    (extra : CutExtra b l (ds ++ turns) H (atPrefix l (ds ++ turns))) :
    Here carry l b (atPrefix l (ds ++ turns)) := by
  exact (boundaryOfStore source atSource fromMain (OutsidePrefix.ofOrdinary ordinary) store rip layout
    budget reentry saved extra).1

end ProvableZdr.Llama2c.Composition.CallLegs
