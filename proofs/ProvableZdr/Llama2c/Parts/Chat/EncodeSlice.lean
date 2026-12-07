import ProvableZdr.Llama2c.Parts.ChatStages

import ProvableZdr.Llama2c.Parts.Chat.EncodeSlice.Paths
import ProvableZdr.Llama2c.Parts.Chat.EncodeSlice.Frame
import ProvableZdr.Llama2c.Parts.Chat.EncodeSlice.Span

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat

open EncodeSlice Llama2c.BuildTokenizer.Encode ScratchDepth.Interior Llama2c.Main.BuildTokenizerSampler

set_option maxRecDepth 20000
set_option maxHeartbeats 1400000

namespace EncodeSlice

private theorem allocationLabel (kind : Allocation) : 0 ≠ kind.label := by cases kind <;> decide

private theorem pageCap {visits : Nat} (bound : visits ≤ 512) :
    paidPageCap (loopFixed visits) visits ≤ chatPageCap 512 := by
  have fixed : ((loopFixed visits).map Budget.need).sum ≤ 457 := by
    cases visits <;> simp only [loopFixed,Nat.succ_ne_zero,↓reduceIte] <;> decide
  change beforeSamplerPages + _ + visits * 24 ≤ beforeSamplerPages + 457 + 512 * 24
  omega

end EncodeSlice

/-- Set up the native encode frame and dispatch to the index or scratch call block. -/
theorem encodeSlice {l ds H} (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (pureLocal : ChatPureLocal)
    (encode : ChatEncodeConcreteFacts l ds) :
    StageSlice l ds H .encode := by
  intro p x start
  obtain ⟨tokens,pos,site,v,m,outer,bytes,J,phase,lt,ready,caller,extras,stdio,input,spent,run,loop⟩ := start
  let entry := atPrefix l ds
  let a := chatActivationAt l ds H
  let ec : ChatCall := ⟨l,a.loop tokens,outer,site,v,m,bytes,pos,Public.history,a.persistent,(512-(pos+1))*Budget.need 57⟩
  let t := Prompt.Encode.called (Prompt.Encode.repeated site) outer.args outer.mem
  let st := t.stack ++ mainCaller
  change Running x l.tid (block 0 Img.Fn.encode.b0 outer.args outer.mem st) at run
  have store : outer.mem = x.machine.external := (running_relation loop.agrees run).store
  have hs : ChatStack st := by
    refine ⟨t.stack,rfl,?_⟩
    intro fr h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨_,_,_,rfl,Or.inl (by decide),True.intro⟩
  obtain ⟨u,w,kind,sp,kept,inputs,branch_,path⟩ := selectedPath (ec := ec) ready
    (store ▸ loop.phys.kernel.filesApart) st hs
  have tokObj : word (chatCaller entry).args 6 = mainBase entry + 368 := by
    have regEq : word (chatCaller entry).args 6 = reg entry .rsi := by
      simp only [chatCaller,word,argsOf_get]; rfl
    exact regEq.trans (chatEntryRegs cut).2.1
  obtain ⟨user,userFit,userStr⟩ := caller.userText
  have frame := prepare (entryEq := rfl) (H := H) (v := u) (w := w) ready caller userFit userStr tokObj
    (store ▸ loop.persistent) extras stdio input sp kept inputs
  have addr : word u 7 + 16 = mainBase entry + 384 := by
    have r : word w 7 = word u 7 := congrArg (Value.get 64) (inputs.kept.get 7 (by decide) (by decide))
    calc
      _ = (mainBase entry + 368) + 16 := congrArg (· + 16) (r.symm.trans frame.di)
      _ = _ := by bv_omega
  rw [addr] at branch_
  obtain ⟨visits,vbound,paid,zero⟩ := loop.paid
  have cap := pageCap (visits := visits) (by omega)
  obtain ⟨rs,history,allowed⟩ := loop.history
  apply leg cut pureLocal (Prefix.start loop.exhausted loop.machine loop.phys loop.agrees) run path
    (fun eq => allocationLabel kind (congrArg Thread.label eq))
    paid cap history
  intro turns y k pref active times replies
  have atEnd := frame.afterTimers times
  have actual : k = y.machine.external := (running_relation pref.agrees active).store
  have checkpoint : ChatCheckpoint l ds (p ++ turns) y :=
    ⟨by simpa only [List.append_assoc] using pref.exhausted,
      by simpa only [List.append_assoc] using pref.atX,pref.agrees,pref.phys,
      actual ▸ atEnd.persistent,rs,by simpa only [List.append_assoc] using replies,allowed⟩
  have gap := OrdinaryTravel.noReturn pref.ordinary
    (OrdinaryTravel.OutsideHeap.noCrossing (paid.closed.receipts.closed cut.closed))
  have newPaid : ChatPaid l ds (ds ++ (p ++ turns)) J (loopFixed visits) visits := by
    rw [←List.append_assoc]
    exact ⟨paid.selected.travel gap (pref.atX ▸ actual ▸ atEnd.extras.mainHeap.inv),
      (fun K ns j h => paid.pages K ns j (receiptsBeforeGap h gap)),paid.closed.gap (List.prefix_append ..) pref.ordinary⟩
  have first : (memLoad outer.mem (mainBase entry + 384) 64 = 0 ↔ kind = Allocation.index) :=
    frame.slot ▸ branch_
  have visitsZero : visits = 0 ↔ kind = Allocation.index := by
    rw [←first,store]
    exact zero
  cases kind with
  | index =>
    have vz := visitsZero.mpr rfl
    have sorted := first.mpr rfl
    change memLoad outer.mem (mainBase (atPrefix l ds) + 384) 64 = 0 at sorted
    subst visits
    refine ⟨.index,tokens,pos,site,v,m,outer,⟨w,k⟩,bytes,user,J,phase,0,lt,vbound,fun _ => rfl,
      checkpoint,?_,ready,caller,userFit,atEnd.saved,atEnd.sp,atEnd.text,atEnd.array,atEnd.obj,atEnd.count,
      atEnd.bos,atEnd.controls,atEnd.df,fun _ => atEnd.di,?_,?_,atEnd.stdio,atEnd.input,atEnd.task,
      (Nat.le_of_eq atEnd.spent),spent,active⟩
    · exact newPaid
    · exact ⟨fun _ => rfl, fun _ => atEnd.slot.trans sorted⟩
    · simpa only [sorted,ite_true] using atEnd.extras
  | scratch =>
    have vn : visits ≠ 0 := fun z => nomatch visitsZero.mp z
    have sorted : memLoad outer.mem (mainBase entry + 384) 64 ≠ 0 := fun h => nomatch first.mp h
    change memLoad outer.mem (mainBase (atPrefix l ds) + 384) 64 ≠ 0 at sorted
    refine ⟨.scratch,tokens,pos,site,v,m,outer,⟨w,k⟩,bytes,user,J,phase,visits,lt,vbound,(fun h => nomatch h),
      checkpoint,?_,ready,caller,userFit,atEnd.saved,atEnd.sp,atEnd.text,atEnd.array,atEnd.obj,atEnd.count,
      atEnd.bos,atEnd.controls,atEnd.df,(fun h => nomatch h),?_,?_,atEnd.stdio,atEnd.input,atEnd.task,
      (Nat.le_of_eq atEnd.spent),spent,active⟩
    · have fixed : loopFixed visits = [512000,4608,256000] := by
        unfold loopFixed
        rw [ite_eq_right vn]
        rfl
      rw [fixed] at newPaid
      exact newPaid
    · exact ⟨fun z => (sorted (atEnd.slot.symm.trans z)).elim, fun h => nomatch h⟩
    · simpa only [ite_eq_right sorted,Bool.false_eq_true,↓reduceIte] using atEnd.extras

end ProvableZdr.Llama2c.Parts.Chat
