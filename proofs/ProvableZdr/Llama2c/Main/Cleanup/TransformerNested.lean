import ProvableZdr.Llama2c.Main.Cleanup.TransformerStateWalk
import ProvableZdr.Llama2c.Main.Cleanup.TransformerReady

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Llama2c.RunState

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

theorem mainStack (s : KernelState) : (mainCall s).rsp=reg s .rsp := by
  unfold Call.rsp mainCall word
  rw [argsOf_get]; rfl

theorem mainObject (s : KernelState) : word (mainCall s).args 7=reg s .rdi := by
  unfold mainCall word
  rw [argsOf_get]; rfl

theorem BlockPrefix.restart {l from_ now x} (span : BlockPrefix l from_ now x) : BlockPrefix l now now x := by
  obtain ⟨_,rfl,h⟩ := span.history
  exact BlockPrefix.start h.exhausted span.state span.memory span.sockets span.zombies span.armed

private theorem restored {l row} (at_ : At l .freeTransformer (atPrefix l row)) :
    (mainCall (atPrefix l row)).ret=Cut.transformerFreed.pc := by
  let s := atPrefix l row
  have sp : (mainCall s).rsp=reg s .rsp := mainStack s
  change memLoad s.external (mainCall s).rsp 64=_
  rw [sp]
  exact Epilogue.loadSaved (v:=Cut.transformerFreed.pc) at_.2.1

noncomputable def nestedReserve (l : Launch) := stateTailReserve l+iterationCost l*15+(3+armedCount l.initial.external)

/-- The transformer tail jumps from block 15 into free_run_state. Both
    destructors use the original main return address throughout this suffix. -/
theorem nestedWalk {l row H now x v m J} (cut : CutState l .freeTransformer row H)
    (at_ : At l .freeTransformer (atPrefix l row))
    (ledger : ReleaseLedger l row now J) (current : BlockPrefix l now now x)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid (Free.Owner.transformer.block 15 v m finalReturn.frames))
    (only : OnlyTask x.machine l.tid) :
    let s := atPrefix l row
    let base := reg s .rsp+8
    AfterWeights l s base (mainCall s) H 15 v m J → RowSuffix l .freeTransformer s (nestedReserve l) now x := by
  intro s base held
  obtain ⟨res,built⟩ := (show Resources l s base ∧ Cleanup.Transformer l H s base from cut.extra)
  let outer := mainCall s
  have rsp : outer.rsp=reg s .rsp := mainStack s
  have sp : outer.rsp=base-8 := rsp.trans (BitVec.add_sub_cancel _ _).symm
  have obj : word outer.args 7=base+80 := (mainObject s).trans (atEntry cut).1
  have old : Retained l s base (mainKeep base) H.dataPages false m J := held.retained
  obtain ⟨w,jump,tail,object_,pos,_,_⟩ := enterState old.heap held.bank sp obj finalReturn.frames
  let t := Free.Owner.state.block 0 w m finalReturn.frames
  have enters : Thread.enterFn Img.image "free_run_state" w m finalReturn.frames=some t :=
    Thread.enter_of_blocks (b:=0) (body:=Img.Fn.free_run_state.b0 Img.place_free_run_state)
      Free.Owner.state.lookup rfl w m finalReturn.frames
  rw [enters] at jump
  have memory : m=x.machine.external := (runningAt ag run).1
  apply (BlockWalk.ofBlock (k:=.transformer) (i:=15) (by decide) jump (memory ▸ current.memory.apart)).prepend current ag run only
  intro finish y z span agree active alone times
  have expired : TimersExpired m z := times
  have moved := old.retime expired
  have bank₀ : BeforeOrdinal outer 15 v m := held.bank
  have bank : OrdinalBank outer v z := bank₀.retime expired
  have tail' := tailArgsExpired tail expired
  let d : Call := ⟨w,z⟩
  have tag : d.ret=Cut.transformerFreed.pc := by
    change memLoad z (word w 4) 64=_
    rw [tail'.sp,bank.footer.sp,bank.footer.pc]; exact restored at_
  have ctl := tailControls bank res.fs tail'
  have state_ := stateReady (d:=d) res built moved held.allocs pos object_ ctl.1 ctl.2 (tag ▸ (by decide))
  have actual : z=y.machine.external := (runningAt agree active).1
  exact runStateWalk cut (fun o returned => bank.footer.returns tail' returned) tag
    (pos.trans (BitVec.add_sub_cancel _ _)) ctl.1
    (ledger.gap cut.closed span (actual ▸ moved.heap.inv)) span.restart agree active alone state_

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
