import ProvableZdr.Llama2c.ChatLoop.NativeEncode.Stages
import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Assembly

namespace ProvableZdr.Llama2c.Parts.Chat.NativeEncode

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Llama2c.BuildTokenizer.Encode
open NativePrompt (Leg)

open NativePrompt (bind mapEnd stageEnd)

private theorem accountCap {visits : Nat} (h : visits ≤ 512) :
    paidPageCap [512000,4608,256000] visits ≤ chatPageCap 512 := by
  change Llama2c.Main.BuildTokenizerSampler.beforeSamplerPages + 457 + visits * 24 ≤
    Llama2c.Main.BuildTokenizerSampler.beforeSamplerPages + 457 + 512 * 24
  omega

theorem Account.paid {l ds J fixed visits p x} (a : Account l ds J fixed visits p x)
    (inv : HeapInv (heapEnv l) x.machine.external J) : ChatPaid l ds (ds ++ p) J fixed visits := by
  obtain ⟨base, turns, rfl, paid, gap⟩ := a.anchor
  have selected := paid.selected.travel gap (by simpa only [List.append_assoc,a.machine] using inv)
  exact ⟨by simpa only [List.append_assoc] using selected, a.pages, a.closed⟩

private theorem timersTrans {a b c : KernelData} (ab : TimersExpired a b) (bc : TimersExpired b c) :
    TimersExpired a c := by
  induction ab with
  | refl => exact bc
  | expire tm found target armed _ ih => exact .expire tm found target armed (ih bc)

private theorem nullAfter {l u m} (h : NullEnd l u) (t : TimersExpired u.cursor.store m) :
    NullEnd l (u.withStore m) := by
  exact ⟨h.1,h.2.1,fun k since task => h.2.2 k (timersTrans t since) task⟩

private theorem toFault {l ds H J fixed visits p x a b} (transport : Transport l ds H)
    (acct : Account l ds J fixed visits p x) (cap : paidPageCap fixed visits ≤ chatPageCap 512)
    (run : Running x l.tid a) (path : Path a b) (ne : a ≠ b) (fault : NullEnd l b) :
    Leg l ds H (FaultPoint l ds) p x :=
  mapEnd (transport acct cap run path ne) (fun ⟨acc,back,elapsed⟩ =>
    ⟨J,fixed,visits,_,acc,cap,back,nullAfter fault elapsed⟩)

theorem runIndex {l ds H} (transport : Transport l ds H) (route : IndexRoute) (timed : InstalledTimers) :
    RunReturn .index l ds H := by
  rintro p x ⟨v,J,o,ctx,first,acct,run,area⟩
  have cap := accountCap (Nat.le_trans ctx.visits (Nat.le_of_lt ctx.pos))
  rcases route ctx area with ⟨w,k,path,installed⟩ | ⟨u,path,ne,fault⟩
  · apply mapEnd (transport acct cap run path (fun eq => (by decide : 46 ≠ 2) (congrArg Thread.label eq)))
    rintro q y ⟨acc,back,elapsed⟩
    have h := timed installed elapsed
    apply Or.inl
    exact ⟨v.tokens,v.pos,v.site,v.caller,v.before,v.outer,⟨w,y.machine.external⟩,v.bytes,v.user,J,
      v.phase,v.visits,ctx.pos,ctx.visits,(fun eq => nomatch eq),⟨acc.exhausted,acc.machine,acc.agrees,acc.phys,
      h.persistent,acc.history⟩,acc.paid h.extras.mainHeap.inv,ctx.ready,ctx.caller,ctx.fit,h.saved,h.sp,
      h.text,h.array,h.obj,h.count,h.bos,h.controls,h.df,(fun eq => nomatch eq),⟨fun eq => False.elim (h.sorted eq),
      fun eq => nomatch eq⟩,h.extras,h.stdio,h.input,h.task,h.spent,ctx.budget,back⟩
  · exact mapEnd (toFault transport acct cap run path ne fault) Or.inr

theorem runScratch {l ds H} (transport : Transport l ds H) (route : ScratchRoute) (timed : ReleaseTimers) :
    RunReturn .scratch l ds H := by
  rintro p x ⟨v,J,o,ctx,_,acct,run,area⟩
  have cap := accountCap (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ctx.visits ctx.pos))
  rcases route ctx area with ⟨w,m,path,release⟩ | ⟨u,path,ne,fault⟩
  · apply mapEnd (transport acct cap run path (fun eq => (by decide : 3 ≠ 21) (congrArg Thread.label eq)))
    rintro q y ⟨acc,back,elapsed⟩
    exact .inl ⟨v,J,word o.values 0,w,y.machine.external,ctx,acc,timed release elapsed,back⟩
  · exact mapEnd (toFault transport acct cap run path ne fault) Or.inr


/-- Use the matching RET tag, concrete malloc call, and selected post together. -/
theorem payMalloc {l ds H} (invoke : Invoke l ds H) : PayMalloc l ds H := by
  rintro a p x ⟨v,J,c,w,r,ctx,first,args,selected,site,call,_,visits,stack,root⟩
  apply mapEnd (invoke root)
  rintro q y ⟨o,rs,K,closed,acct,resume⟩
  let hc := SelectedEncode.mallocCall l (atPrefix l ds) J (a.child c w)
  have size : (mallocSite a).request = some (word hc.call.args 7).toNat := by
    change (mallocSite a).request = some (word w 7).toNat
    rw [args.bytes]
    cases a <;> rfl
  have isMalloc : (mallocSite a).request.isSome = true := by cases a <;> rfl
  have post := closed.post
  rw [site,call,isMalloc,ite_eq_left rfl,size] at post
  have memory := closed.memory
  rw [site,call,isMalloc,ite_eq_left rfl] at memory
  have after := (selected.heap w args).2 o K ⟨post,memory⟩
  rw [site,visits] at acct
  refine ⟨v,K,o,ctx,first,acct,resume _ ?_,after⟩
  have tag := post.returns.1
  change o.tag = some ⟨64,(a.child c w).ret⟩ at tag
  rw [a.returnWord selected.room args] at tag
  rw [stack,EncodeNative.frames,Thread.ret_call,tag,ite_eq_left (by simp [Frame.accepts]),
    Thread.enter_of_func encodeFn]
  cases a <;> rfl

theorem indexStage {l ds H} (openCall : Dispatch l ds H) (invoke : Invoke l ds H)
    (install : RunReturn .index l ds H) (fault : FaultLeg l ds H) : StageSlice l ds H .index := by
  intro p x src
  apply bind (openCall .index src)
  intro q y gate
  apply bind (payMalloc invoke .index gate)
  intro q y returned
  -- The scratch successor is a handoff at the last ordinary instruction.
  obtain ⟨live, start, advance⟩ := install returned
  refine ⟨fun a z => live a z ∨ NativeSlice l ds H a z, .inl start, ?_⟩
  rintro a z (h | ⟨tail, atZ, next⟩)
  · refine ⟨(advance h).1, fun stop go eff => ?_⟩
    rcases (advance h).2 stop go eff with more | (done_ | trapped)
    · exact .inl (.inl more)
    · exact .inr ⟨.scratch,done_⟩
    · exact .inl (.inr (fault trapped))
  · exact ⟨(next atZ).1, fun stop go eff => ((next atZ).2 stop go eff).imp_left
      (fun more => .inr ⟨tail,more,next⟩)⟩

theorem scratchStage {l ds H} (openCall : Dispatch l ds H) (invoke : Invoke l ds H)
    (body : RunReturn .scratch l ds H) (release : OpenFree l ds H) (finish : FinishFree l ds H)
    (fault : FaultLeg l ds H) : StageSlice l ds H .scratch := by
  intro p x src
  apply bind (openCall .scratch src)
  intro q y gate
  apply bind (payMalloc invoke .scratch gate)
  intro q y returned
  apply bind (body returned)
  rintro q y (ready | trapped)
  · exact stageEnd (bind (release ready) (fun gate => finish gate))
  · exact fault trapped

end ProvableZdr.Llama2c.Parts.Chat.NativeEncode
