import ProvableZdr.Llama2c.RunState.Machine.GuardMessage
import ProvableZdr.Llama2c.RunState.Machine.GuardRoute
import ProvableZdr.Llama2c.RunState.Machine.EndpointCarry

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Composition.CallLegs Mallocng Llama2c.Main Llama2c.Main.Cleanup
open Fn.malloc_run_state

set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

private theorem returnWalk {c v m} (footer : Footer c v m) (tag : c.ret=LegPlans.Site.transformer.pc)
    (files : Basic.Space.FilesApart m) :
    ∃ (o : Out) (n : Nat), n≤9 ∧ c.Returns o ∧ o.store=m ∧ o.values[22]=v[22] ∧
      WrapperWalk n (block 21 (b21 π) v m (LegPlans.Site.transformer.frames [])) (LegPlans.Site.transformer.back o []) := by
  obtain ⟨o,finish,abi,store,df⟩ := epilogueBlock footer
  have popped := LegPlans.Site.ret (s:=LegPlans.Site.transformer) (outer:=[]) (by rw [abi.1,tag])
  have step := ((Thread.blockStep_eq_done finish).2 (LegPlans.Site.transformer.frames [])).trans popped
  have path : StepsN image 8 (block 21 (b21 π) v m (LegPlans.Site.transformer.frames [])) (LegPlans.Site.transformer.back o []) :=
    StepsN.of_blockStep (F:=ir π) RunState.lookup step
  exact ⟨o,8,by decide,abi,store,df,WrapperWalk.ofBlock rfl path (by decide) files⟩

/-- The guard uses the same grants on both branches. Its normal RET goes to the
    actual main continuation. A failed check takes the five-instruction call
    to fwrite before invoking the message suffix. -/
theorem guardSuffix {l row H session endCost v m J g now x}
    (here : Here carry l .state (atPrefix l row))
    (cut : CutState l .state row H) (entry : Entry (callerAt l (atPrefix l row) H session))
    (message : MessageSuffix l endCost)
    (pt : FieldPosition l row (callerAt l (atPrefix l row) H session) (LegPlans.Site.transformer.frames [])
      17 (b17 π) v m J g now x) (order : g.map Grant.field=Field.all) :
    RowSuffix l .state (atPrefix l row)
      (max endCost (armedCount l.initial.external)+(53+armedCount l.initial.external)) now x := by
  let s := atPrefix l row
  let p := callerAt l s H session
  let outer := LegPlans.Site.transformer.frames []
  obtain ⟨site,seen⟩ := pt.native
  obtain ⟨actual,times,run⟩ := pt.active
  have final_ := site.finalMemory entry
  have log := pt.account.ledger.log (by simp)
  have fromRow : row <+: now := log.receipts.prefix
  obtain ⟨w,sp,df,controls,normal|failed⟩ :=
    guardRoute (site.snapshot entry) outer site.here.sys.files final_.here.sys.files
  · obtain ⟨checked,n,bound,guard⟩ := normal
    have retWord : Word s (reg s .rsp) 8 0x4011f7 := here.1.2.1
    have tag : (callAt s).ret=LegPlans.Site.transformer.pc := by
      change memLoad s.external (callAt s).rsp 64=_
      rw [(entryArgs cut.saved).1]
      exact BuildTokenizerSampler.loadOfWord (retWord.readable (by decide)) (by decide) (retWord.bound (by decide)) retWord (by decide)
    obtain ⟨o,k,kcap,abi,stored,flags,tail⟩ := returnWalk (site.footer entry sp controls) tag final_.here.sys.files
    have path := guard.trans tail
    obtain ⟨initial,hist,replay⟩ := WrapperWalk.retime times (t:=block 17 (b17 π) v m outer) rfl path
    apply RowSuffix.weaken (replay.prepend pt.current pt.agree run pt.only (reserve:=armedCount l.initial.external) ?_) (by omega)
    intro ended y actual' span ag active alone more
    have timers : TimersExpired (Guard.finalStore v m) actual' := stored ▸ combineExpiries hist more
    let out : Out := {o with store:=actual'}
    have running : Running y l.tid (LegPlans.Site.transformer.back out []) := active
    have store : actual'=y.machine.external := (runningAt ag running).1
    have history := store ▸ timers
    have inv := (heapAfterExpiries history final_.here.inv final_.here.sys).1
    have account := pt.account.travel cut.closed span (span.state ▸ inv)
    obtain ⟨turns,ending,path_⟩ := span.history
    have reached : row <+: ended := fromRow.trans ⟨turns,ending.symm⟩
    obtain ⟨suffix,rfl⟩ := reached
    have closed := (account.ledger.log (by simp)).receipts.closed cut.closed
    have frontBound := account.frontBound
    obtain ⟨boundary,stop⟩ := normalBoundary (o:=out) cut entry site seen checked history abi
      ((flags.trans df) ▸ site.df) ag running (ending ▸ path_.exhausted) span.state account.heap frontBound closed span.memory
    exact RowSuffix.finishWith stateReturnContinuation (fun h a ext => stateReturnExternal h a (Nat.le_refl _) ext) stop ag boundary
  · obtain ⟨bad,n,bound,guard⟩ := failed
    obtain ⟨read,err,room⟩ := messageAccess cut entry site sp
    obtain ⟨args,push,input⟩ := Diagnostic.fwrite w (Guard.finalStore v m) outer read room
    obtain ⟨t,entered⟩ : ∃ t, Thread.enterFn image "fwrite" args (Diagnostic.pushed w (Guard.finalStore v m) 0x4017af) (Diagnostic.frames 23 0x4017af outer)=some t := by
      rw [Thread.enterFn_of_func Musl.Stdio.Fwrite.lookup]
      exact ⟨_,rfl⟩
    rw [entered] at push
    have step : StepsN image 5 (block 22 (b22 π) w (Guard.finalStore v m) outer) t :=
      StepsN.of_blockStep (F:=ir π) RunState.lookup push
    have path := guard.trans (WrapperWalk.ofBlock rfl step (by decide) final_.here.sys.files)
    obtain ⟨initial,hist,replay⟩ := WrapperWalk.retime times (t:=block 17 (b17 π) v m outer) rfl path
    apply RowSuffix.weaken (replay.prepend pt.current pt.agree run pt.only (reserve:=endCost) ?_) (by omega)
    intro ended y actual' span ag active alone more
    obtain ⟨turns,ending,path_⟩ := span.history
    have ex := ending ▸ path_.exhausted
    exact message cut entry site seen order bad sp df controls input (input.stream.trans err) entered
      (fromRow.trans ⟨turns,ending.symm⟩) (BlockPrefix.start ex span.state span.memory span.sockets span.zombies span.armed)
      ag alone actual' (combineExpiries hist more) active

end ProvableZdr.Llama2c.RunState.Machine
