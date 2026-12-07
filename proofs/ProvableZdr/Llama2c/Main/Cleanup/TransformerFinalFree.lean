import ProvableZdr.Llama2c.Main.Cleanup.TransformerInvoke
import ProvableZdr.Llama2c.Main.Cleanup.TransformerFooter
import ProvableZdr.Llama2c.Main.Cleanup.RowSuffix

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Llama2c.Calls Llama2c.RunState

/-- Both tail jumps reuse main's original return word. The allocator's RET
    runs main block 30 on that same caller stack. -/
noncomputable def finalReturn : InnerFreeReturn where
  pc := Cut.transformerFreed.pc
  frames := LegPlans.Site.freeTransformer.frames []
  returned o := LegPlans.Site.freeTransformer.back o []
  pops := fun word_ hp => LegPlans.Site.ret (hp.returns.1.trans
    (congrArg (fun q : BitVec 64 => some (⟨64,q⟩ : Value)) word_))
  registers := fun ag run => ⟨(backRegisters ag run).1,(backRegisters ag run).2.2.2.1⟩

/-- Eliminate the actual last free from free_run_state, returning directly
    to main with all preceding heap receipts and the same final heap witness. -/
theorem finalFree {l row entry x t H J d rule n}
    (cut : CutState l .freeTransformer row H)
    (abi : ∀ o, d.Returns o → (⟨argsOf (Machine.ThreadContext.capture (atPrefix l row)),(atPrefix l row).external⟩ : Call).Returns o)
    (prior : let s := atPrefix l row; let base := reg s .rsp+8
      Retained l s base (mainKeep base) H.dataPages false d.mem J) :
    let base := reg (atPrefix l row) .rsp+8
    let hc : HeapCall := ⟨d,heapEnv l,J,0x418078,protectedRanges base true (mainKeep base)⟩
    ReleaseArrival l .freeTransformer row entry x hc J Cut.transformerFreed.pc →
    (freeSpec rule).pre hc d.args x.machine.external →
    Thread.enterFn Img.image "free" d.args x.machine.external finalReturn.frames=some t →
    Agrees Img.instrs.lifting x → Running x l.tid t → OnlyTask x.machine l.tid →
    CallsSegment Img.instrs.lifting l.tid ReplyHistory (NativeEnd l Img.instrs (freeSpec rule) hc finalReturn.frames) n [] t →
    RowSuffix l .freeTransformer (atPrefix l row)
      (armedCount l.initial.external+(n+1+armedCount l.initial.external)) entry x := by
  intro base hc actual pre enters ag run alone body
  obtain ⟨res,_⟩ := (show Resources l (atPrefix l row) base ∧ Cleanup.Transformer l H (atPrefix l row) base from cut.extra)
  apply prependFree finalReturn actual pre enters ag run alone body
  intro q i y o rs K finish _ memory exhausted state agree after_ _ safe pipe heap receipts budget _ hp removed bytes
  have sp : d.rsp=base+968-976 := by
    have same := hp.returns.2.1.symm.trans (abi o hp.returns).2.1
    change d.rsp+8=word (argsOf (Machine.ThreadContext.capture (atPrefix l row))) 4+8 at same
    have capture : word (argsOf (Machine.ThreadContext.capture (atPrefix l row))) 4 =
        reg (atPrefix l row) .rsp := argsOf_get64 _ 4 (by decide)
    rw [capture] at same
    dsimp only [base]; bv_omega
  have finished := prior.release (d:=d) res (bankHere res prior.heap true)
    (fun _ member => List.mem_append_right _ member) (offset:=976) (by decide) sp hp removed bytes
  have back := rowReturn cut exhausted state agree after_ safe pipe (abi o hp.returns) hp.df finished heap receipts budget
  exact RowSuffix.finish (.inr rfl) (back.back cut exhausted state pipe) agree (back.boundary cut exhausted (state ▸ pipe))

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
