import ProvableZdr.Llama2c.CallLegs.AnnotatedSites
import ProvableZdr.Llama2c.RunState.Machine.TerminalExpiry
import ProvableZdr.Llama2c.RunState.Machine.Boundary
import ProvableZdr.Llama2c.RunState.Machine.ReturnStdio
import ProvableZdr.Llama2c.RunState.Machine.KernelCarry
import ProvableZdr.Llama2c.Calls.AllocatorReplies.Safety

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Constructor Mallocng Llama2c.Main

/-- Build the complete normal endpoint on the same exhausted prefix at which
    the invocation ledger supplies the heap. -/
theorem normalBoundary {l ds tail H J session v m g} {o : Out} {x : LinuxUserProofs.VM.State Img.image}
    (cut : CutState l .state ds H) (entry : Entry (callerAt l (atPrefix l ds) H session))
    (site : Constructor.At (callerAt l (atPrefix l ds) H session) 17 v m J g)
    (seen : Reached (callerAt l (atPrefix l ds) H session) 17 v m J g)
    (checked : Checked (pointers g))
    (history : TimersExpired (Guard.finalStore v m) x.machine.external)
    (abi : (callAt (atPrefix l ds)).Returns o) (df : o.values[22].get 1 = 0)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid (LegPlans.Site.transformer.back o []))
    (ex : (Ladder.trace P l.initial (ds++tail)).ending=.exhausted) (arrived : atPrefix l (ds++tail)=x.machine)
    (account : HeapAt l (ds++tail) J)
    (frontBound : ∀ K ns k, Receipts l (ds++tail) K ns k →
      K.dataPages ≤ (throughState.reverse.map Budget.need).sum)
    (closed : OrdinaryTravel.OutsideHeap l (ds++tail))
    (physical : Calls.AllocatorReplies.PhysicalFacts l x.machine) :
    SiteBoundary l .transformerBack (ds++tail) ∧ RowStop l .state (atPrefix l ds) x.machine := by
  let p := callerAt l (atPrefix l ds) H session
  have installedWords := Guard.installed (site.objectRead entry) (site.snapshot entry).room site.here.window.injective
    (site.snapshot entry).last (Constructor.object_slots site.obj site.cells)
  rw [site.obj] at installedWords
  have source : KernelFacts l {x.machine with external:=p.call.mem} := cut.kernel.of_store rfl
  have memory := site.finalMemory entry
  have kernel := kernelAfterGuard source rfl entry.task seen memory history
  have io := staticAtReturn cut entry site seen history
  have files : StdioInv l x.machine J := io.stdio cut.files physical.pipe
  have order : g.map Grant.field=Field.all := by
    have all : Field.all.take (17-1)=Field.all := by decide
    exact site.order.trans all
  exact boundaryAtReturn cut entry seen order memory installedWords checked history abi df ag run ex arrived account frontBound closed
    files kernel physical.safe

end ProvableZdr.Llama2c.RunState.Machine
