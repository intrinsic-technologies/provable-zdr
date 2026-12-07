import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableFrame
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableContext
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableFiles
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TablePrepared

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Llama2c.Main.BuildTokenizerSampler Llama2c.Main.Cleanup Img Build

/-- An actual table RET restores the caller's large keep list for the next
    call and the smaller TokFrame used through the piece loop. -/
theorem tableReturned (a : Allocation) (site : a = .table ∨ a = .scores)
    {l entry H₀ ds H x j w finish y o rs J pages}
    (slot : TokenizerSlot l H₀ (atPrefix l entry))
    (old : FrontReached l entry H₀ ds H x j 80) (files : BeforeFopen l entry H x.machine)
    (retain : ∀ r ∈ H₀.allocs, r ∈ H.allocs) (cur : x.machine.external.current = some l.tid)
    (prepared : TablePrepared (mainCaller (atPrefix l entry)) (entryCall (atPrefix l entry))
      (tableCall l H (atPrefix l entry) w x.machine.external) a.guard)
    (paid : TablePayment l ds finish (tableCall l H (atPrefix l entry) w x.machine.external) o rs J pages)
    (ex : (Ladder.trace P l.initial finish).ending = .exhausted) (dest : atPrefix l finish = y.machine)
    (ag : Agrees instrs.lifting y) (run : Running y l.tid (block (a.label+1) a.afterBody o.values o.store entryStack))
    (only : OnlyTask y.machine l.tid) (acct : FrontAccount l J (j+1)) (all_ : FrontBound l finish (j+1)) :
    let s := atPrefix l entry
    let hc := tableCall l H s w x.machine.external
    FrontReached l entry H₀ finish J y (j+1) 72 ∧ BeforeFopen l entry J y.machine ∧
      AtScores (mainCaller s) (entryCall s) o.values 0x418078 ∧
      Calls.HeapHere hc.E J hc.tp hc.keep o.store (mainCaller s).rsp 32712 56 := by
  let s := atPrefix l entry
  let caller := mainCaller s
  let hc := tableCall l H s w x.machine.external
  have input : hc.call.mem = (atPrefix l ds).external := congrArg (fun s : KernelState => s.external) old.state.symm
  have regOut := prepared.registers.returned paid.post
  have sp : hc.call.rsp = caller.rsp-1056 := prepared.registers.sp
  have floor : 0x416fe0 ≤ (scratchBase hc).toNat := by
    have pos : (caller.rsp-2080).toNat = caller.rsp.toNat-2080 := prepared.heap.window.at_ (k:=2080) (by decide)
    have addr : scratchBase hc = caller.rsp-2080 := by
      unfold scratchBase; rw [sp]; change caller.rsp-1056-1024=caller.rsp-2080; bv_omega
    have low := slot.layout.stackBase
    change 0x419000 ≤ (reg s .rsp+8+968).toNat-32712 at low
    rw [←mainCaller_rsp] at low
    rw [addr,pos]; dsimp only [caller]; omega
  have phys : Calls.AllocatorReplies.PhysicalFacts l y.machine := dest ▸ paid.physical
  have out : o.store = y.machine.external := paid.stored.trans (congrArg (fun s : KernelState => s.external) dest)
  obtain ⟨fileNext,before⟩ := files.afterTable old.frame.beforeChat prepared.ready paid.post rfl rfl rfl out floor
    (fun _ hr => tableCall.statics hr) tableCall.path phys
  have top : caller.rsp.toNat+56 ≤ AddressSpace.userAddressLimit := by rw [mainCaller_rsp]; exact slot.top
  have frame := paid.frame a site (old.state ▸ old.frame) slot.transformerMem retain rfl rfl input (old.state ▸ cur)
    (mainCaller_rsp s) sp top prepared.heap (fun _ hr => tableCall.mainKeep hr) tableCall.saves
    (tableCall.model old.frame) dest ag run regOut (dest ▸ before)
  have build := frame.built
  obtain ⟨n,owned⟩ := (build.owns 9 (by decide)).resolve_left build.classifier
  have geom : ReadCheckpoint.StdioLayout hc.E hc.tp caller.rsp 32712 56 := by rw [mainCaller_rsp]; exact slot.layout
  exact ⟨⟨ex,dest,ag,only,phys,paid.heap,dest ▸ frame,acct,all_⟩,fileNext,regOut,
    mainHeapFromPost geom prepared.heap paid.post owned⟩

/-- A table malloc preserves old allocations and the static GS word. -/
theorem tableMemoryReturned {l entry H J ds finish x w o rs J' pages j guard}
    (old : FrontReached l entry H ds J x j 80)
    (mem : FrontMemory (atPrefix l entry) H x.machine.external)
    (sub : ∀ r ∈ H.allocs, r ∈ J.allocs)
    (prep : TablePrepared (mainCaller (atPrefix l entry)) (entryCall (atPrefix l entry))
      (tableCall l J (atPrefix l entry) w x.machine.external) guard)
    (paid : TablePayment l ds finish (tableCall l J (atPrefix l entry) w x.machine.external) o rs J' pages) :
    FrontMemory (atPrefix l entry) H o.store := by
  let c := tableCall l J (atPrefix l entry) w x.machine.external
  refine ⟨fun r hr i hi => (paid.kept r (sub r hr) i hi).trans (mem.bytes r hr i hi), ?_⟩
  apply GsGlobal.afterHeap (c := c) mem.gs old.frame.heap.inv paid.post old.frame.layout.dataSeg rfl
  have sp := prep.registers.sp
  rw [mainCaller_rsp] at sp
  let S := reg (atPrefix l entry) .rsp + 8 + 968
  have addr : scratchBase c = S - 2080 := by
    unfold scratchBase
    change c.call.rsp - 1024 = _
    change c.call.rsp = S - 1056 at sp
    rw [sp]; bv_omega
  have pos : (S - 2080).toNat = S.toNat - 2080 := old.frame.heap.window.at_ (k := 2080) (by decide)
  rw [addr, pos]
  have floor := old.frame.layout.stackBase
  change 0x419000 ≤ S.toNat - 32712 at floor
  exact Nat.le_trans floor (Nat.sub_le_sub_left (by decide : 2080 ≤ 32712) S.toNat)

end ProvableZdr.Llama2c.BuildTokenizer.Machine
