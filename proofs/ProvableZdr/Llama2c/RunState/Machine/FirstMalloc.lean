import ProvableZdr.Llama2c.RunState.Machine.FieldFront
import ProvableZdr.Llama2c.RunState.Machine.InnerPhase

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Composition.CallLegs Mallocng ScratchDepth.Interior

/-- A completed physical front makes the nested invariant at its actual
    decision prefix. Its ledger and data limit come from this field's occupied stack. -/
theorem enterFirstMalloc {l cutDs H row f root target now y args} (c : HeapCall)
    (cut : CutState l .state cutDs H) (phase : FrontPhase l f row root target now y 0)
    (pre : (callocSpec replyRule).pre c c.call.args c.call.mem)
    (site : Calloc.MallocSite c args) (bytes : Calloc.count c.call=f.bytes)
    (where_ : c.call.rsp=(callAt (atPrefix l cutDs)).rsp-128)
    (en : Thread.enterFn image "malloc" args (Calloc.pushed c.call Calloc.mallocPC)
      (.call "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::root.stack)=some target)
    (active : HeapInvocation.Live l root root.key.entry root.start)
    (walk : Walked l root.key.entry root.start root.stack)
    (loc : CallocReach.certificate.InteriorPC l root.key.entry root.start root.stack)
    (ag : Agrees instrs.lifting root.start) (only : OnlyTask root.start.machine l.tid)
    (run : Running root.start l.tid (Calloc.blk 0 Fn.calloc.b0 c.call.args c.call.mem root.stack))
    (rootPC : (atPrefix l root.key.entry).RIP=0x406040) (closed : OrdinaryTravel.OutsideHeap l root.key.entry)
    (account : HeapAt l root.key.entry c.H) (every : EveryReceipt l root.key.entry (allowanceBefore f))
    (env : c.E=heapEnv l) (limit : CurrentDataLimit c.call.mem) :
    ∃ aliases, InnerRun l f row root aliases now y (atStore (Calloc.inner c args) y.machine.external) args target := by
  obtain ⟨native,fresh,paid,budget,data,aliases,ledger,same,keys⟩ :=
    fieldFrontHandoff c cut phase pre site bytes where_ en active walk loc ag only run rootPC closed account every env limit
  obtain ⟨_,_,_,_,states⟩ := walk
  have reads := mallocEntryRegisters native.entered phase.cursor.1.agrees native.running
  have floor := (nestedStackBounds cut where_).1
  rw [←site.sp,reads.2.1] at floor
  exact ⟨aliases,native,phase.cursor.1.agrees,phase.cursor.1.alone,floor,(states phase.inside).1.environment.2.2,
    site.size.trans bytes,env,paid,budget,data,ledger,same,keys,fresh⟩

end ProvableZdr.Llama2c.RunState.Machine
