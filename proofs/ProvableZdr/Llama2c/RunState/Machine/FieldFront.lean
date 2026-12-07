import ProvableZdr.Llama2c.RunState.Machine.FrontNoRet
import ProvableZdr.Llama2c.RunState.Machine.FrontPhase
import ProvableZdr.Llama2c.RunState.Machine.FrontEntry

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Composition.CallLegs Mallocng ScratchDepth.Interior

/-- Initialize the exact first phase of a field using the real three linked
    blocks. The endpoint has the same arguments and pushed native frame. -/
theorem startFieldFront {l row} {f : Field} {root : HeapInvocation} (c : HeapCall)
    (pre : (callocSpec replyRule).pre c c.call.args c.call.mem)
    (count : (word c.call.args 7).toNat=f.elements) (width : (word c.call.args 6).toNat=f.width)
    (ag : Agrees instrs.lifting root.start) (only : OnlyTask root.start.machine l.tid)
    (run : Running root.start l.tid (Calloc.blk 0 Fn.calloc.b0 c.call.args c.call.mem root.stack))
    (active : HeapInvocation.Live l root root.key.entry root.start)
    (ledger : InvocationLedger l row root.key.entry root.start [] []) :
    ∃ args target, Calloc.MallocSite c args ∧
      Thread.enterFn image "malloc" args (Calloc.pushed c.call Calloc.mallocPC)
        (.call "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::root.stack)=some target ∧
      FrontPhase l f row root target root.key.entry root.start 12 := by
  obtain ⟨args,t,en,walk,site⟩ := markedFieldFront f c root.stack pre.1 count width
  have files : t.cursor.store.openFiles=root.start.machine.external.openFiles := by
    have mem : c.call.mem=root.start.machine.external := (runningAt ag run).1
    obtain ⟨_,edit,_⟩ := Calloc.entry_saves pre.1 Calloc.mallocPC
    obtain ⟨_,backing⟩ := edit.eq
    rw [Thread.enterFn_store en,←mem,backing]
  exact ⟨args,t,site,en,FrontPhase.start active (ProperCursor.start walk ag run only files) ledger⟩

/-- Both the physical first malloc and its pending outer calls are indexed by
    the observed prefix. The current process and RLIMIT_DATA survive the frame push. -/
theorem fieldFrontHandoff {l cutDs H row f root target now y args} (c : HeapCall)
    (cut : CutState l .state cutDs H) (phase : FrontPhase l f row root target now y 0)
    (pre : (callocSpec replyRule).pre c c.call.args c.call.mem)
    (site : Calloc.MallocSite c args) (bytes : Calloc.count c.call=f.bytes)
    (where_ : c.call.rsp=(callAt (atPrefix l cutDs)).rsp-128)
    (en : Thread.enterFn image "malloc" args (Calloc.pushed c.call Calloc.mallocPC)
      (.call "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::root.stack)=some target)
    (active : HeapInvocation.Live l root root.key.entry root.start)
    (walk : Walked l root.key.entry root.start root.stack) (loc : CallocReach.certificate.InteriorPC l root.key.entry root.start root.stack)
    (ag : Agrees instrs.lifting root.start) (only : OnlyTask root.start.machine l.tid)
    (run : Running root.start l.tid (Calloc.blk 0 Fn.calloc.b0 c.call.args c.call.mem root.stack))
    (rootPC : (atPrefix l root.key.entry).RIP=0x406040) (closed : OrdinaryTravel.OutsideHeap l root.key.entry)
    (account : HeapAt l root.key.entry c.H) (every : EveryReceipt l root.key.entry (allowanceBefore f))
    (env : c.E=heapEnv l) (limit : CurrentDataLimit c.call.mem) :
    let frames := Frame.call (σ:=KernelData) "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::root.stack
    let inner := atStore (Calloc.inner c args) y.machine.external
    let inv : HeapInvocation := ⟨⟨now,some f.bytes,Calloc.mallocPC⟩,y,frames⟩
    NestedAdmission l args inner frames target y ∧ inv.Live l now y ∧
      HeapAt l now c.H ∧ EveryReceipt l now (allowanceBefore f) ∧ CurrentDataLimit (atPrefix l now).external ∧
      ∃ aliases, InvocationLedger l row now y (aliases++[root]) [] ∧
        (∀ a∈aliases, SameCaller l root a) ∧ ∀ a∈aliases++[root], FieldKey l f a := by
  intro frames inner inv
  obtain ⟨i,tid,stk,sp,states⟩ := walk
  have callFacts := (states phase.inside).1.environment.2.2
  have arrived := phase.inside.physical
  obtain ⟨pc,_,_,fresh,_,_,opened⟩ := nestedAtFrontEnd cut f c root.stack pre site bytes where_ en phase.cursor.1
    arrived.1 arrived.2 callFacts.socketAbsent callFacts.zombies
  have heapNow : HeapInv (heapEnv l) (atPrefix l now).external c.H := by
    rw [arrived.2,←env]
    exact opened.pre.1.inv
  obtain ⟨reached,bound,group⟩ := phase.arrived active ⟨i,tid,stk,sp,states⟩ loc ag run only
    (Calloc.enter0 ..) rootPC pc.rip closed account every heapNow
  have times := phase.cursor.1.arrived.2
  rw [Thread.enterFn_store en] at times
  obtain ⟨_,edit,_⟩ := Calloc.entry_saves pre.1 Calloc.mallocPC
  obtain ⟨_,same⟩ := edit.eq
  have launchLimit : CurrentDataLimit (Calloc.pushed c.call Calloc.mallocPC) :=
    limit.of_currentProcess (by rw [same];rfl)
  exact ⟨opened,fresh,reached,bound,arrived.2 ▸ launchLimit.of_currentProcess (openResourcesAfterExpiries times).1,group⟩

end ProvableZdr.Llama2c.RunState.Machine
