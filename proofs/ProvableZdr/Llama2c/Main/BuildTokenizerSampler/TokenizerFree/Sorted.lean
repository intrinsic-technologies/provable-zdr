import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree.LoopCall
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree.Footer
import ProvableZdr.Llama2c.Main.Cleanup.ReturnExpiry

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Mallocng.ScratchDepth.Interior Llama2c.BuildTokenizer Cleanup

private theorem loadAfter {m k} (times : TimersExpired m k) (addr : BitVec 64) (n : Nat) :
    memLoad k addr n=memLoad m addr n := by
  induction times with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

def sortedCost (l : Launch) (n : Nat) := armedCount l.initial.external+freeCost l n+ordinaryCost l 5

/-- The sorted-index release is a tail jump with main's existing caller
frame. The first matching RET establishes the physical outer row handoff. -/
theorem sorted {l row p x I t idx H n v m}
    (cut : CutState l .freeTokenizer row I) (ready : Free.Ready (plan l row I t idx))
    (limit : CallsBudgetAt Img.image "free" (freeSpec replyRule) 0 n)
    (regs : Free.RegsAt (plan l row I t idx) v) (data_ : Free.State (plan l row I t idx) 32002 m H)
    (at_ : AtCursor l row p H (Free.block 6 Img.Fn.free_tokenizer.b6 v m sortedReturn.frames) x) :
    RowSuffix l .freeTokenizer (atPrefix l row) (sortedCost l n) p x := by
  let c := callAt (atPrefix l row)
  obtain ⟨w,go,args⟩ := Free.tailSite sortedReturn.frames (data_.tail regs) regs.df
  rw [entered] at go
  apply blockSpan (bound:=5) cut.closed rfl go (by decide) _ p x at_
  intro entry z atFree
  obtain ⟨times,running⟩ := wrapperAt atFree
  have live := stateAfterTimers data_ times
  have actual : BuildTokenizer.Free.TailArgs c idx w z.machine.external := ⟨args.ptr,args.sp,args.saved,(loadAfter times _ _).trans args.ret,args.df⟩
  obtain ⟨hc,a⟩ := ready.finalCall v z.machine.external H live regs w actual
  have pre := a.prepared live ready actual.ptr
  have slot : FreeTokenizerSlot l I (atPrefix l row) := cut.extra
  have outerRet : c.ret=Cut.tokenizerFreed.pc := by
    change memLoad (atPrefix l row).external c.rsp 64=_
    rw [show c.rsp=reg (atPrefix l row) .rsp from callAt_rsp _]
    exact Epilogue.loadSaved slot.2
  have pc : hc.call.ret=sortedReturn.pc := a.call ▸ actual.ret.trans outerRet
  have adr : hc.call.rsp=reg (atPrefix l row) .rsp-BitVec.ofNat 64 0 := by
    rw [a.call]; change word w 4=reg (atPrefix l row) .rsp-0
    exact (actual.sp.trans (callAt_rsp _)).trans (by bv_omega)
  have wEq : hc.call.args=w := congrArg Call.args a.call
  apply invoke sortedReturn cut atFree.toPoint atFree.agrees (wEq ▸ running) atFree.only limit
    (wEq ▸ pre) a.env a.heap pc (by decide) adr
  intro finish y o J phys ag run alone heap store hp removed bytes
  have fr := a.live o J hp removed bytes
  have retained : Machine.FreeFrame l (reg (atPrefix l row) .rsp+8) (atPrefix l row).external o.store J := by
    change Machine.FreeFrame l ((callAt (atPrefix l row)).rsp+8) (atPrefix l row).external o.store J at fr
    rwa [callAt_rsp] at fr
  have back := rowReturn cut phys.exhausted phys.state ag run phys.safe phys.pipe (actual.returns a.call hp) hp.df
    retained (store ▸ phys.carry) heap phys.history.walk phys.history.budget
  have stop := back.back cut phys.exhausted phys.state phys.pipe
  exact RowSuffix.finishWith (fun h => AfterFree.continuation .tokenizer h)
    (fun h a e => AfterFree.externalStep .tokenizer h a (Nat.le_refl _) e)
    stop ag (back.boundary cut phys.exhausted (phys.state ▸ phys.pipe))

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree
