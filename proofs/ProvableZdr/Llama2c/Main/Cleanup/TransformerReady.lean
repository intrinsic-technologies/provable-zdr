import ProvableZdr.Llama2c.Main.Cleanup.TransformerBranches
import ProvableZdr.Llama2c.Main.Cleanup.ReturnCut

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Mallocng Llama2c.Calls Llama2c.RunState

set_option maxRecDepth 8192

/-- After close, the embedded destructor receives its actual ABI entry and
    the remaining sixteen allocations. Its last free returns directly to main. -/
theorem ready {l s base H} {d : Call} (res : Resources l s base) (built : Cleanup.Transformer l H s base)
    (start : Retained l s base (freeKeep s.external base) H.dataPages true d.mem H)
    (sp : d.rsp=base-8) (obj : word d.args 7=base+80) (fs : word d.args 53=0x418078)
    (df : d.args[22].get 1=0) (ret : d.ret.toNat<Memory.userLimit) :
    Free.Transformer.Ready (destructorPlan l s base d H) := by
  refine ⟨weightsPrefix res built start sp obj fs df,?_,?_⟩
  · intro a v m J rs held
    cases a with
    | classifier => exact classifierReady res built sp obj fs held
    | mapping => exact mappingReady res built sp obj fs held
    | fd => exact descriptorReady res built sp obj fs held
  intro v m J rs held
  obtain ⟨old,bank,allocs⟩ := (show AfterWeights l s base d H 15 v m J from held)
  change Retained l s base (mainKeep base) H.dataPages false m J at old
  refine ⟨tailRoom old.heap bank sp,bank.footer,bank.object,?_⟩
  intro w args
  let c : Call := ⟨w,m⟩
  have stack : c.rsp=base-8 := args.sp.trans (bank.footer.sp.trans sp)
  have ptr : word w 7=base+216 := by
    rw [args.ptr]; change word v 3+136=_; rw [bank.object,obj]; bv_omega
  have control := tailControls bank fs args
  have tag : c.ret=d.ret := by change memLoad m (word w 4) 64=d.ret; rw [args.sp,bank.footer.sp,bank.footer.pc]
  refine ⟨statePlan l s base H.dataPages c J,rfl,rfl,rfl,rfl,
    stateReady res built old allocs stack ptr control.1 control.2 (tag ▸ ret),?_⟩
  intro o releases post
  obtain ⟨K,retained,left⟩ := post.frame
  refine ⟨K,retained,?_⟩
  change K.allocs=Free.remaining (transformerField s.external (base+80)) H.allocs (10+16)
  rw [left,allocs]
  exact remainingFrom _ _ 10 16

noncomputable def planAt (l : Launch) (ds : List Decision) (H : HeapState) : Free.Transformer.Plan :=
  let s := atPrefix l ds
  destructorPlan l s (reg s .rsp+8) ⟨argsOf (Machine.ThreadContext.capture s),s.external⟩ H

private theorem startAt {l ds H} (at_ : At l .freeTransformer (atPrefix l ds))
    (cut : CutState l .freeTransformer ds H) :
    let s := atPrefix l ds
    let base := reg s .rsp+8
    Retained l s base (freeKeep s.external base) H.dataPages true s.external H := by
  intro s base
  obtain ⟨res,built⟩ := (show Resources l s base ∧ Cleanup.Transformer l H s base from cut.extra)
  have warm := built.initialized cut.heap.inv
  have heap := heapHereWithMapping (res.heapHere cut.heap.inv (heapSysAtCut cut.kernel) cut.shutdown warm) built.mapping
  exact Retained.start (l:=l) (source:=s) (base:=base) heap warm at_.1.current cut.kernel built.descriptor

private theorem capturedSP (s : KernelState) : (⟨argsOf (Machine.ThreadContext.capture s),s.external⟩ : Call).rsp=reg s .rsp := by
  unfold Call.rsp word
  rw [argsOf_get]; rfl

private theorem capturedPtr (s : KernelState) : word (argsOf (Machine.ThreadContext.capture s)) 7=reg s .rdi := by
  unfold word; rw [argsOf_get]; rfl

private theorem entryRet {l ds} (at_ : At l .freeTransformer (atPrefix l ds)) :
    let s := atPrefix l ds
    let d : Call := ⟨argsOf (Machine.ThreadContext.capture s),s.external⟩
    d.ret.toNat<Memory.userLimit := by
  intro s d
  have sp : d.rsp=reg s .rsp := capturedSP s
  have caller : Word s (reg s .rsp) 8 0x4012ad := at_.2.1
  change (memLoad s.external d.rsp 64).toNat<Memory.userLimit
  rw [sp,Epilogue.loadSaved (v:=(0x4012ad:BitVec 64)) caller]; decide

/-- Native admission from the reached cut, including its actual return word,
    constructor-owned allocations, checkpoint mapping and descriptor. -/
theorem readyAt {l ds H} (at_ : At l .freeTransformer (atPrefix l ds)) (cut : CutState l .freeTransformer ds H) :
    Free.Transformer.Ready (planAt l ds H) := by
  let s := atPrefix l ds
  let base := reg s .rsp+8
  let d : Call := ⟨argsOf (Machine.ThreadContext.capture s),s.external⟩
  obtain ⟨res,built⟩ := (show Resources l s base ∧ Cleanup.Transformer l H s base from cut.extra)
  have sp : d.rsp=reg s .rsp := capturedSP s
  have ptr : word d.args 7=base+80 := (capturedPtr s).trans (atEntry cut).1
  exact ready (d:=d) res built (startAt at_ cut) (sp.trans (BitVec.add_sub_cancel _ _).symm) ptr res.fs res.df
    (entryRet at_)

theorem admits {l ds H} (at_ : At l .freeTransformer (atPrefix l ds)) (cut : CutState l .freeTransformer ds H) :
    let p := planAt l ds H
    Free.Transformer.spec.pre p p.outer.args (atPrefix l ds).external :=
  ⟨⟨rfl,rfl⟩,readyAt at_ cut⟩

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
