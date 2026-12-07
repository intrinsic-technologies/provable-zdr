import ProvableZdr.Llama2c.Main.Cleanup.SamplerRow
import ProvableZdr.Llama2c.Main.Cleanup.FreeWalk
import ProvableZdr.Llama2c.Main.Cleanup.ReturnExpiry
import ProvableZdr.Llama2c.Calls.AllocatorReplies.Interior

namespace ProvableZdr.Llama2c.Main.Cleanup
open X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs Mallocng

set_option maxRecDepth 15000
set_option maxHeartbeats 1300000

private abbrev stack := LegPlans.Site.freeSampler.frames []
private abbrev spec (l : Launch) := freeSpec (HeapReply (some l.tid))
private abbrev Inside (l : Launch) (ds now : List Decision) (x : State Img.image) :=
  AllocatorInterior l Img.instrs ds (samplerEntryVM l ds) stack now x

/-- The heap frame supplies physical file bytes at the returned VM, including
    pages no longer present in its address space. -/
private theorem retFrame {l : Launch} {ds H x y u o rs}
    (start : Safe l.initial (atPrefix l ds) l.tid l.ports)
    (before : Safe l.initial x.machine l.tid l.ports) (pipe : PipeFrame l x.machine)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid u)
    (ret : ReturnThread Img.image stack o u) (pop : Thread.ret Img.image stack o=.next (LegPlans.Site.freeSampler.back o []))
    (post : (spec l).post (freeCallAt l H (atPrefix l ds)) o rs)
    (ag' : Agrees Img.instrs.lifting y) (run' : Running y l.tid (LegPlans.Site.freeSampler.back o [])) :
    Safe l.initial y.machine l.tid l.ports ∧ PipeFrame l y.machine := by
  have same := thread_step_store (ret.step.trans pop)
  rw [(ScratchDepth.Interior.running_relation ag run).store,(ScratchDepth.Interior.running_relation ag' run').store] at same
  have mem := (Cleanup.samplerBackRegisters ag' run').2.2.2.2.2.2
  obtain ⟨_,_,hp,_,_⟩ := post
  have files : FileSystemUnchanged (atPrefix l ds) y.machine := by
    change y.machine.external.fileSystem=_ ∧ _
    rw [mem]
    exact hp.frame.files
  refine ⟨BuildTokenizerSampler.safeBacking before same ?_,BuildTokenizerSampler.pipeFrameBacking pipe same⟩
  intro p member i bound
  have initial : p∈l.initial.external.fileSystem.pages := before.files.1 ▸ member
  exact (files.2 _ (start.files.1 ▸ initial) _ bound).trans
    ((start.files.2 _ initial _ bound).trans (before.files.2 _ initial _ bound).symm)

private theorem returnFrame {l ds H}
    (cut : CutState l .freeSampler ds H) (at_ : At l .freeSampler (atPrefix l ds))
    (active : ∀ {now x}, Inside l ds now x → Safe l.initial x.machine l.tid l.ports ∧ PipeFrame l x.machine)
    (depth : AllocatorStackBound l Img.instrs ds (samplerEntryVM l ds) stack)
    (pcs : FreePCExclusion l ds (samplerEntryVM l ds) stack)
    (wrapper : ScratchDepth.Interior.WrapperIdentity 0x406127 l ds (samplerEntryVM l ds) stack) :
    FreeRowReturn l .freeSampler (spec l) (freeCallAt l H (atPrefix l ds)) ds (samplerEntryVM l ds) stack := by
  refine ⟨active,?_⟩
  intro now x acc u o inside _ ag run ret post
  have pop := samplerPops at_.2.1 post
  refine ⟨LegPlans.Site.freeSampler.back o [],pop,?_⟩
  intro i y go ag' run' _
  obtain ⟨safe,pipe⟩ := active inside
  obtain ⟨safe',pipe'⟩ := retFrame at_.2.2 safe pipe ag run ret pop post ag' run'
  have finish := rowPrefixNext inside.physical.1 (inside.physical.2.symm ▸ (step_next go).1)
  let key := samplerEntryAt at_
  have ledger := FreeLog.atReturn key depth (freeEntryRoom cut) (FreeEntryAt.ofWrapper key pcs wrapper) inside run ret go
  obtain ⟨_,row⟩ := samplerReturn cut at_ finish.2 finish.1 ag' run' safe' pipe' (fun pc popped => by
    obtain ⟨receipt,rest⟩ := ledger.seal ⟨pc,popped⟩
    exact ⟨receipt,rest.receipts⟩) post
  exact row.back cut finish.1 finish.2 pipe'

/-- The single native row, including every timer decision, the RET into main
    and its interval, from the linked free closure's write-form table. -/
theorem samplerFreeWithWrites {l : Launch} (writes : BuildTokenizerSampler.ClosureWrites ScratchDepth.Interior.FreeReach.certificate) :
    NativeCallAt carry l .freeSampler ∧ SiteInterval l .freeSampler (some .samplerFreed) := by
  obtain ⟨n,limit⟩ := public_free_satisfies (HeapReply (some l.tid)) 0
  let cap := n+1+armedCount l.initial.external
  apply samplerFreeAndSitesOfWalk l (armedCount l.initial.external+cap)
  intro ds H ex cut here
  let start := samplerEntryVM l ds
  let c := freeCallAt l H (atPrefix l ds)
  let t := Cleanup.after .sampler c.call
  have enter : Thread.enterFn Img.image "free" c.call.args start.machine.external stack=some t :=
    (Cleanup.linkedCallee .sampler c.call).1
  obtain ⟨ag,run,only⟩ := Cleanup.nativeEntry .sampler here
  have pre := samplerFreeAdmission here.1 cut
  obtain ⟨depth,_,pcs,wrapper,ranked,walked,observed⟩ := samplerInteriorFacts cut enter pre ag run only
  have memory : Calls.AllocatorReplies.PhysicalFacts l start.machine :=
    Calls.AllocatorReplies.PhysicalFacts.entry here.1.2.2 here.2.2.1 cut.kernel.toKernelStore here.1.1.current
  have active {now x} (inside : Inside l ds now x) := Calls.AllocatorReplies.interiorFacts writes walked
    (fun h => (pcs h).1) memory inside
  have returns := returnFrame cut here.1 (fun h => ⟨(active h).safe,(active h).pipe⟩)
    depth (FreePCExclusion.ofInterior pcs) wrapper
  let walk := returns.walkWith (fun stop => destructorReturnContinuation (.inl rfl) stop)
    (fun stop => externalAtDestructorReturn (.inl rfl) stop) walked observed ranked (fun _ _ h => h.elim) cap
  obtain ⟨u,ent,segment⟩ := limit c c.call.args start.machine.external (Nat.le_refl _) pre stack
  cases Option.some.inj (enter.symm.trans ent)
  obtain ⟨_,progress,_,atEntry⟩ := segment Img.instrs.knows Img.instrs.lifting l.tid here.1.1.current only _ ReplyHistory []
  refine ⟨_,⟨walk,?_,Nat.le_refl _⟩⟩
  apply Or.inl
  exact ⟨n+1,[],by simpa only [List.append_nil] using (AllocatorInterior.entryState (G:=Img.instrs) (stack:=stack) (start:=start) ex rfl),
    by rw [List.append_nil]; exact NativeReplies.start,.running ag run only (progress.callSteps n [] t atEntry),
    Nat.add_le_add_left cut.kernel.armedBound (n+1)⟩

end ProvableZdr.Llama2c.Main.Cleanup
