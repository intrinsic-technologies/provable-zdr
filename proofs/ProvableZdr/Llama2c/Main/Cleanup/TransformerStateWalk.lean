import ProvableZdr.Llama2c.Main.Cleanup.TransformerFold
import ProvableZdr.Llama2c.Main.Cleanup.TransformerFinalFree

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Llama2c.RunState

set_option maxRecDepth 12000

theorem tailArgsExpired {k v w m z} (args : Free.TailArgs k v m w) (times : TimersExpired m z) :
    Free.TailArgs k v z w := by
  refine ⟨?_,args.sp,args.bx.trans (retimedLoad times ..).symm,args.kept⟩
  cases k with
  | transformer => exact args.ptr
  | state => exact args.ptr.trans (retimedLoad times ..).symm

abbrev mainCall (s : KernelState) : Call := ⟨argsOf (Machine.ThreadContext.capture s),s.external⟩

noncomputable def stateTailReserve (l : Launch) := armedCount l.initial.external+
  (freeCost+1+armedCount l.initial.external)+(3+armedCount l.initial.external)

/-- The last run-state block pops RBX and jumps to free on main's caller stack. -/
theorem stateTailWalk {l row H d initial now x v m J rs}
    (cut : CutState l .freeTransformer row H)
    (abi : ∀ o, d.Returns o → (mainCall (atPrefix l row)).Returns o)
    (caller : d.ret=Cut.transformerFreed.pc)
    (stack : d.rsp=reg (atPrefix l row) .rsp)
    (fs : word d.args 53=0x418078)
    (ledger : ReleaseLedger l row now J) (current : BlockPrefix l now now x)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid (Free.Owner.state.block 15 v m finalReturn.frames))
    (only : OnlyTask x.machine l.tid) :
    let s := atPrefix l row
    let base := reg s .rsp+8
    let p := statePlan l s base H.dataPages d initial
    Free.State.Ready p → p.holds 15 v m J rs →
    RowSuffix l .freeTransformer s (stateTailReserve l) now x := by
  intro s base p ready held
  obtain ⟨res,_⟩ := (show Resources l s base ∧ Cleanup.Transformer l H s base from cut.extra)
  obtain ⟨pop,read,_,_,_⟩ := ready.last v m J rs held
  obtain ⟨w,jump,arguments⟩ := Free.tail .state v m finalReturn.frames pop (fun _ => read)
  obtain ⟨t,ent⟩ := calleeEntry w m finalReturn.frames
  change _=Thread.Outcome.ofOption (Thread.enterFn Img.image "free" w m finalReturn.frames) at jump
  rw [ent] at jump
  have memory : m=x.machine.external := (runningAt ag run).1
  apply (BlockWalk.ofBlock (k:=.state) (i:=15) (by decide) jump (memory ▸ current.memory.apart)).prepend current ag run only
  intro finish y z span agree active alone history
  have timers : TimersExpired m z := Thread.enterFn_store ent ▸ history
  have old : OrdinalAt l s base (mainKeep base) H.dataPages false d p.fields initial 15 v m J := held
  have moved := old.retime timers
  have bank : OrdinalBank d v z := moved.bank
  have tail := tailArgsExpired arguments timers
  obtain ⟨_,_,foot,_,admits⟩ := ready.last v z J rs moved
  obtain ⟨_,_,pre,_⟩ := admits w tail
  let call : Call := ⟨w,z⟩
  let hc : HeapCall := ⟨call,heapEnv l,J,0x418078,protectedRanges base true (mainKeep base)⟩
  have atStack : call.rsp=d.rsp := tail.sp.trans foot.sp
  have depth : call.rsp=base+968-976 := by rw [atStack,stack]; dsimp only [s,base]; bv_omega
  have tag : call.ret=Cut.transformerFreed.pc := by
    change memLoad z (word w 4) 64=_; rw [tail.sp,foot.sp,foot.pc]; exact caller
  have e := bankHere res moved.retained.heap true
  have ctl := tailControls bank fs tail
  have native : (freeSpec replyRule).pre hc w z := innerFree (d:=call) res true e depth pre.1.ret ctl.1 ctl.2
    pre.2.1 (scratchProtected moved.retained.heap.window true (scratchMain res true))
  have store : z=y.machine.external := (runningAt agree active).1
  have atFree : Thread.enterFn Img.image "free" w y.machine.external finalReturn.frames=some (t.withStore z) :=
    store ▸ retimedEntry ent z
  have preY : (freeSpec replyRule).pre hc w y.machine.external := store ▸ native
  have arrival := ledger.arriveFree cut span preY atFree agree active rfl rfl tag (offset:=976) (by decide) depth
  exact finalFree (d:=call) cut (fun o ret => abi o (foot.returns tail ret)) moved.retained arrival
    preY atFree agree active alone (nativeBudget preY atFree active alone)

/-- From free_run_state's reached entry, all sixteen releases pay their
    individual intervals, ending on the physical return to main. -/
theorem runStateWalk {l row H d initial now x}
    (cut : CutState l .freeTransformer row H)
    (abi : ∀ o, d.Returns o → (mainCall (atPrefix l row)).Returns o)
    (caller : d.ret=Cut.transformerFreed.pc) (stack : d.rsp=reg (atPrefix l row) .rsp)
    (fs : word d.args 53=0x418078)
    (ledger : ReleaseLedger l row now initial) (current : BlockPrefix l now now x)
    (ag : Agrees Img.instrs.lifting x)
    (run : Running x l.tid (Free.Owner.state.block 0 d.args d.mem finalReturn.frames)) (only : OnlyTask x.machine l.tid) :
    let s := atPrefix l row
    let p := statePlan l s (reg s .rsp+8) H.dataPages d initial
    Free.State.Ready p → RowSuffix l .freeTransformer s (stateTailReserve l+iterationCost l*15) now x := by
  intro s p ready
  apply ordinalFold (p:=p) (k:=.state) cut rfl ready.toPrefixReady finalReturn.frames
    (stack.trans (BitVec.add_sub_cancel _ _).symm) rfl (fun _ _ _ _ _ _ => Iff.rfl)
    _ 15 (i:=0) rfl ledger current ag run only ready.entry
  intro end_ y J v m rs paid prefix_ agree back one held
  exact stateTailWalk cut abi caller stack fs paid prefix_ agree back one ready held

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
