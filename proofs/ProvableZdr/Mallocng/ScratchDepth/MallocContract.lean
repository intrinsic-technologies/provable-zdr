import ProvableZdr.Mallocng.ScratchDepth.DedicatedContract
import ProvableZdr.Mallocng.ScratchDepth.GroupedRoutes
import ProvableZdr.Mallocng.Public.ColdParent

namespace ProvableZdr.Mallocng.ScratchDepth

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open Malloc Malloc.Public AllocSlot

private theorem bounded_parent_post {x d v H sc o J zs} (a : ParentActivation x d v H sc)
    (out : ParentOutput x.c sc ⟨x.args,nestedCallMem x.v x.m⟩ H (parentClass (unitsAt x.m sc))
      (16*unitsAt x.m sc+12) 1 o J) (frame : HeapFrameW x.c.H (ownWrites x.c 720) x.c.call.mem o.store J)
    (trace : ∀ r∈zs, SiteReply x.c.E x.c.call.mem.current r) : (parentSpecFor (SlotTailAt 720)).post x o zs := by
  have live := parent_ancestor_locals a out
  obtain ⟨issued,unlisted,_⟩ := out.held _ a.child.issued a.child.unused
  have reps (r) (hr : r∈x.rs++zs) := (List.mem_append.mp hr).elim (a.reps r) (trace r)
  refine ⟨out.returns,?_⟩
  rcases out.index with neg | selected
  · exact parent_failed_tail_with_frame true a.pre a.child a.nested a.kept a.entered out.returns out.df out.mem out.caller
      live issued unlisted out.init neg out.path reps (fun _ => frame)
  · exact parent_selected_tail_with_frame true a.pre a.child a.nested a.parent a.count a.savedCount a.kept a.entered
      out.returns out.df out.mem out.caller live issued unlisted ((out.smaller sc a.entry.larger).trans a.child.empty)
      selected out.path out.vacancies reps (fun _ => frame)

/-- The parent selected at block 101 has at most three levels left. Run the rank-3
contract on that invocation and return its actual heap and stack frame to block 102. -/
theorem cold_parent_at_depth : SatisfiesCalls image "alloc_slot" (parentSpecFor (SlotTailAt 720)) := by
  intro limit
  obtain ⟨bound,run⟩ := parent_run_with_frame true 3 0
  refine ⟨bound,?_⟩
  intro x args m _ pre s
  obtain ⟨d,v,H,sc,act⟩ := parent_activation_at pre
  obtain ⟨_,_,rfl,rfl,_⟩ := pre
  let y : ParentInvocation := ⟨x.c,sc,⟨x.args,nestedCallMem x.v x.m⟩,H,parentClass (unitsAt x.m sc),16*unitsAt x.m sc+12,1⟩
  have level : frameBound y.sc ≤ 3 := by
    have lev := act.input.levels
    change 1+frameBound y.sc≤4 at lev; omega
  obtain ⟨t,enter,play⟩ := run y x.args (nestedCallMem x.v x.m) (Nat.zero_le _)
    ⟨rfl,rfl,level,act.input⟩ s
  refine ⟨t,enter,?_⟩
  intro K L tid cur alone α obs acc
  apply ProvableZdr.Llama2c.Calls.mapEnd (play K L tid cur alone α obs acc)
  intro seen u finished
  rcases finished.returnOrStop with ⟨o,zs,ret,⟨trace,J,out⟩,entries⟩ | stopped
  · exact CallsEnd.of_returnThread ret (bounded_parent_post act out.outcome (out.frame rfl) trace) entries
  · exact .inr stopped

/-- The exported malloc symbol satisfies its ordinary precondition with a
720-byte return frame on every allocation size and every permitted kernel reply. -/
theorem malloc_scratch_le (Rule : KernelState × Decision → Prop) :
    SatisfiesCalls image "malloc" (mallocTightSpec 720 Rule) := by
  have metas := refined (refined AM.am_satisfies_sites amDF) am_frame
  obtain ⟨d,dedicated⟩ := dedicated_edge_at_depth publicMetaRoom.dedicated metas
  obtain ⟨g,groups⟩ := grouped_routes publicMetaRoom.slot metas
  have whole : Edge Dedicated (FooterAt 720) d := by
    intro c s rs t hp h K L tid task α obs acc target b next
    apply dedicated hp h task obs acc target b
    intro zs u done
    apply next zs u
    have room := Nat.le_trans (by decide : 720≤stackScratch) hp.stack.1
    cases done with
    | failed state frame reps => exact .failed state (widen_frame frame room (by decide)) reps
    | selected state frame reps => exact .selected state (widen_frame frame room (by decide)) reps
  have parent : Edge Parent101 (SlotTailAt 720) _ := parent_edge_to cold_parent_at_depth
  have sign : Edge (SlotTailAt 720) (FooterAt 720) _ := Edge.trans (Q:=Slot19At 720)
    slot_tail_at_depth (slot_finish_at_depth (by decide) (by decide))
  have cold : Edge Parent101 (FooterAt 720) _ := Edge.trans (Q:=SlotTailAt 720) parent sign
  have done : Edge (FooterAt 720) (FooterAt 720) 0 := by
    intro c s rs t hp h K L tid task α obs acc endAt b next
    simpa only [Nat.zero_add] using next rs t h
  have finish : Edge GroupRoute (FooterAt 720) _ :=
    Edge.either (P:=FooterAt 720) (Q:=Parent101) done cold
  exact public_malloc_tight_at_depth (satisfies_of_edges_at_depth (by decide) (by decide) promote whole
    (Edge.trans (P:=SlotCall) (Q:=GroupRoute) (R:=FooterAt 720) groups finish) Rule)

end ProvableZdr.Mallocng.ScratchDepth
