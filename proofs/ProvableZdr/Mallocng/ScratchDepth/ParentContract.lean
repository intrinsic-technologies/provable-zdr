import ProvableZdr.Mallocng.Public.ParentCalls

namespace ProvableZdr.Mallocng.ScratchDepth

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (ExecWithin)
open Malloc Malloc.Public AllocSlot

/-- The same recursive game supports the original post and the post retaining the
720-byte frame. In both cases the abstract heap is the witness for this return. -/
def ParentReceipt (keepFrame : Bool) (x : ParentInvocation) (o : Output) (J : HeapState) : Prop :=
  let result := ParentOutput x.c x.home x.d x.H x.sc x.n x.depth o J
  if keepFrame then result ∧ HeapFrameW x.c.H (ownWrites x.c 720) x.c.call.mem o.store J else result

theorem ParentReceipt.make {keepFrame x o J} (state : ParentOutput x.c x.home x.d x.H x.sc x.n x.depth o J)
    (frame : keepFrame=true → HeapFrameW x.c.H (ownWrites x.c 720) x.c.call.mem o.store J) :
    ParentReceipt keepFrame x o J := by
  cases keepFrame with
  | false => exact state
  | true => exact ⟨state,frame rfl⟩

theorem ParentReceipt.outcome {keepFrame x o J} (h : ParentReceipt keepFrame x o J) :
    ParentOutput x.c x.home x.d x.H x.sc x.n x.depth o J := by
  cases keepFrame with
  | false => exact h
  | true => exact h.1

theorem ParentReceipt.frame {keepFrame x o J} (h : ParentReceipt keepFrame x o J) (eq : keepFrame=true) :
    HeapFrameW x.c.H (ownWrites x.c 720) x.c.call.mem o.store J := by
  subst keepFrame; exact h.2

def parentRunWithFrame (keepFrame : Bool) (rank : Nat) : CallsSpec :=
  {parentRunSpec rank with post := fun x o rs =>
    (∀ r∈rs, SiteReply x.c.E x.c.call.mem.current r) ∧ ∃ J, ParentReceipt keepFrame x o J}

theorem parent_terminal_with_frame {keepFrame} {x : ParentInvocation} {rank bound label args m out J zs}
    {body : Placement → Body KernelData} (loc : (Fn.alloc_slot.ir place_alloc_slot).blocks label=some (body place_alloc_slot))
    (run : ExecWithin image bound (AllocSlot.blk label body args m []) out)
    (result : ParentReceipt keepFrame x out J) (trace : ∀ r∈zs, SiteReply x.c.E x.c.call.mem.current r)
    (s : Frames) {K : Knows} {L : Lifting image K} {tid : Tid} {α : Type} {obs : KernelState → Decision → List α}
    (acc : List α) :
    CallsSegment L tid obs (CallsEnd (K:=K) image (parentRunWithFrame keepFrame rank) x s tid obs acc) bound
      (acc++callsObserved obs zs) (AllocSlot.blk label body args m s) := by
  apply ProvableZdr.Llama2c.Musl.Mman.tail_returned run rfl (fun hi => hi "alloc_slot" _ label _ func_alloc_slot loc)
    (show (parentRunWithFrame keepFrame rank).post x out zs from ⟨trace,J,result⟩)
  rintro o k file opened state deadline time found target armed ⟨reps,J,h⟩
  exact ⟨reps,J,ParentReceipt.make
    (parent_output_timers {o with store:=k} (.expire time found target armed (.refl _)) h.outcome)
    (fun kept => (h.frame kept).expiredKernel time found target armed)⟩

end ProvableZdr.Mallocng.ScratchDepth
