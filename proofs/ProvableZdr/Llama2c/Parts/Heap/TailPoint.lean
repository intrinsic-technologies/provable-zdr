import ProvableZdr.Llama2c.Parts.ChatNativeRules
import ProvableZdr.Llama2c.ChatLoop.TerminalReturn
import ProvableZdr.Llama2c.Main.Cleanup.HeapKernel
import ProvableZdr.Llama2c.Main.BuildTransformer.TransformerSites

namespace ProvableZdr.Llama2c.Parts.Heap

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat

namespace PushBody
open ScratchDepth.Interior Llama2c.Main.Cleanup Musl.Stdio

set_option maxRecDepth 24000
set_option maxHeartbeats 220000

private theorem mainRequests {l y out} (run : Running y l.tid (Llama2c.Main.LegPlans.Site.chat.back out [])) :
    ChatRequests l y := by
  have impossible {e} (h : ∃ task, y.machine.external.task? l.tid = some task ∧ task.phase = .syscall e) : False := by
    obtain ⟨a,found,user⟩ := run.user
    obtain ⟨b,stored,sys⟩ := h
    cases Option.some.inj (found.symm.trans stored)
    rw [user] at sys
    contradiction
  exact ⟨fun _ pending => (impossible pending.2.1).elim,fun _ _ _ h => (impossible h).elim⟩

private theorem mainDecode {l y out} (ag : Agrees Img.instrs.lifting y)
    (run : Running y l.tid (Llama2c.Main.LegPlans.Site.chat.back out [])) : ChatDecode l y := by
  intro z i _ _ _
  exact (Composition.TransformerEnter.wrapperObservations ag run List.mem_cons_self).1 i

private theorem mainWrites {l y out J t sorted} (ag : Agrees Img.instrs.lifting y)
    (run : Running y l.tid (Llama2c.Main.LegPlans.Site.chat.back out []))
    (frame : Public.MainFrame (heapEnv l) l.ports.model 0x418078 J out t sorted) : ChatWrites l y := by
  have rd := frame.window.readAt (k := 912) (n := 8) (by decide) (by decide)
  have addr : word out.values 4 + 968 - BitVec.ofNat 64 912 = word out.values 4 + 56 := by bv_omega
  rw [addr] at rd
  obtain ⟨w,load,_⟩ := Llama2c.Main.LegPlans.Cleanup.samplerLoad out.values out.store [] rd
  intro z i u v src step go
  obtain rfl := src.thread_eq run
  obtain ⟨_,next,after,_⟩ := Img.instrs.run_step step ag run i
  have lookup : Img.image.func (Llama2c.Main.LegPlans.Site.chat.back out []).fn = some (Img.Fn.main.ir Img.place_main) := rfl
  rw [Thread.step_last lookup (by change ¬ 1 < 1; decide), ←Thread.blockStep_of_func lookup] at step
  cases load.symm.trans step
  rw [go] at next
  cases next
  have mem : z.machine.external = y.machine.external :=
    (running_relation (ag.of_step Img.instrs.runRule go) after).store.symm.trans (running_relation ag run).store
  unfold Ladder.FileSystemUnchanged
  rw [mem]
  exact ⟨rfl,fun _ _ _ _ => rfl⟩

private theorem tailCap (visits : Nat) (bounded : visits ≤ 512) :
    paidPageCap (ChatCallSite.tail.afterFixed visits) (ChatCallSite.tail.afterVisits visits) ≤ chatPageCap 512 := by
  by_cases zero : visits = 0 <;>
    simp [ChatCallSite.afterVisits,ChatCallSite.afterFixed,ChatCallSite.fixed,loopFixed,zero,
      paidPageCap,chatPageCap,Llama2c.Main.BuildTokenizerSampler.afterSamplerPages,show Budget.need 57 = 24 by decide] <;> omega

private theorem frameOfValues {E model tp J} {o p : Public.Out} {t sorted}
    (f : Public.MainFrame E model tp J o t sorted) (v : p.values = o.values) (m : p.store = o.store) :
    Public.MainFrame E model tp J p t sorted := by
  cases p
  cases o
  cases v
  cases m
  exact ⟨⟨f.fs,f.df,f.aligned,f.window,f.foreignStack,f.stackBase,f.transformer,f.owns,f.distinct,
    f.classifier,f.fd,f.descriptor,f.length,f.mapping,f.tokenizer,f.vocab,f.scores,f.index,
    f.count,f.records,f.indexOwned,f.separate,f.sampler⟩,f.errno,f.threadPointer⟩

private theorem tail {l ds H} (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds)) : TailPoint l ds H := by
  intro p x r active u out i y rs J body site run ret go resumed closed
  let finish := (ds ++ p) ++ [.run i]
  have path := body.inside
  have completed := rowPrefixNext path.physical.1 (path.physical.2.symm ▸ (step_next go).1)
  have phys := body.admitted.phys
  obtain ⟨entry,entered,atEntry⟩ := body.admitted.entered
  have pre := body.admitted.pre
  rw [site] at entered pre
  change Thread.enterFn Img.image "free" _ _ _ = _ at entered
  rw [Thread.enterFn_of_func (show Img.image.func "free" = some (Img.Fn.free.ir Img.place_free) from rfl)] at entered
  cases entered
  have store : r.call.call.mem = r.invocation.start.machine.external := pre.1.holds.2.symm
  have stack := body.admitted.finalStack.mpr site
  obtain ⟨owner,pc,keep,tp⟩ := body.admitted.tail site
  obtain ⟨v,tokens,tail,owned,array⟩ := owner.frame
  have env := body.admitted.env
  have shape : r.call = ⟨r.call.call,heapEnv l,r.call.H,0x418078,chatFinalKeep (atPrefix l ds)⟩ := by
    rw [←env,←keep,←tp]
  have hp := closed.post
  have memory := closed.memory
  rw [site] at hp memory
  change HeapPost r.call out J freeScratch none at hp
  change J.allocs = _ ∧ BytesKept r.call.call.mem out.store J.allocs at memory
  have post : HeapPost ⟨r.call.call,heapEnv l,r.call.H,0x418078,chatFinalKeep (atPrefix l ds)⟩ out J freeScratch none := shape ▸ hp
  obtain ⟨t,sorted,data⟩ := mainData_afterTokenFree cut owner.persistent owner.owner tail owned array post
    (by simpa only [tail.arg] using memory.1) memory.2
  have frame : Public.MainFrame (heapEnv l) l.ports.model 0x418078 J out t sorted :=
    ⟨data,post.errno,data.fs⟩
  refine ⟨?_,t,sorted,frame⟩
  obtain ⟨_,_,_,_,walk⟩ := body.walked
  have ag := (walk path).1.environment.1
  have endAg := ag.of_step Img.instrs.runRule go
  have atMain := running_relation endAg resumed
  have atY : atPrefix l finish = y.machine := completed.2
  have back : ThreadRel Img.instrs 0 (Llama2c.Main.LegPlans.Site.chat.back out []) (atPrefix l finish) := atY ▸ atMain
  have abi := tail.returned hp.returns
  have popped : Thread.ret Img.image r.invocation.stack out = .next (Llama2c.Main.LegPlans.Site.chat.back out []) := by
    rw [stack]
    apply Llama2c.Main.LegPlans.Site.ret (s := .chat) (outer := []) (o := out)
    exact abi.1.trans (congrArg (fun pc : BitVec 64 => some (⟨64,pc⟩ : Value)) (chatEntryReturnWord cut here))
  have before := body.physical (phys.toPhysicalFacts atEntry.current) path
  have same := thread_step_store (ret.step.trans popped)
  rw [(running_relation ag run).store,atMain.store] at same
  have safe : Spec.Llama2c.Safe l.initial y.machine l.tid l.ports := by
    apply Llama2c.Main.BuildTokenizerSampler.safeBacking before.safe same
    have files : Ladder.FileSystemUnchanged r.invocation.start.machine y.machine := by
      unfold Ladder.FileSystemUnchanged
      rw [←atMain.store,←store]
      exact hp.frame.files
    intro p member off bound
    have initial := before.safe.files.1 ▸ member
    exact (files.2 _ (phys.safe.files.1 ▸ initial) _ bound).trans
      ((phys.safe.files.2 _ initial _ bound).trans (before.safe.files.2 _ initial _ bound).symm)
  have kernel := kernelAfterHeap (z := atPrefix l finish) phys.kernel atEntry.current pre.1.inv.1 env store closed.store.symm hp
  have paid := closed.paid
  have legal := body.admitted.legal
  rw [site] at paid legal
  have bounded : r.visits ≤ 512 := legal.1 ▸ legal.2
  have budget : BudgetAt l .chatBack J := ⟨r.visits,bounded,paid.selected.2⟩
  have pages : ChatPages l finish 512 := by
    intro K ns k hist
    have bound := paid.pages K ns k hist
    exact Nat.le_trans bound (tailCap _ bounded)
  have static {range} (h : range ∈ FileHeap.staticRanges) : range ∈ chatFinalKeep (atPrefix l ds) :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))
  have window : Public.RemainingAtFree l ⟨r.call.call,heapEnv l,r.call.H,0x418078,chatFinalKeep (atPrefix l ds)⟩ :=
    Public.RemainingAtFree.ofWindow owner.stdio.input owner.stdio.staticIn (static (by decide))
  let a := chatHeapActivation l (atPrefix l ds) H (ChatPersistent l (atPrefix l ds))
    (fun _ _ _ => False) (fun _ _ _ _ => False)
  have normal : Public.Normal a out rs := by
    refine ⟨abi,closed.trace.allowed,?_,window.afterFree post (static (by decide)),?_⟩
    · exact (Output.Epilogue.spentAfterHeap l post (static (by decide)) (static (by decide))) ▸ owner.stdio.budget
    · exact ⟨r.call.call,r.call.H,tokens,[],rs,J,t,sorted,rfl,owned,tail.arg,closed.trace,post,
        memory.1,memory.2,frame,owner.persistent,owner.stdio,owner.owner.inv,tail.stack⟩
  have endpoint := chatNormalRowReturn cut normal post frame owner.persistent owner.stdio owner.owner.inv tail.stack
    back endAg resumed completed.1 completed.2 (List.append_assoc ds p [.run i]) (atY ▸ safe)
    ⟨paid.selected.1,paid.closed.receipts,budget,kernel⟩
  have stop := endpoint.back cut completed.1 completed.2 (Llama2c.Main.BuildTokenizerSampler.pipeFrameBacking before.pipe same)
  have rip : (Machine.ThreadContext.capture (atPrefix l finish)).RIP = 0x401293 := endpoint.atBack.1.rip
  have ordinary : ¬ Llama2c.Main.BuildTokenizerSampler.publicAt l finish := by
    rintro ⟨pc,n,atPC,req⟩
    rw [←atPC.rip,rip] at req
    contradiction
  have sites : SiteFacts l finish := by
    apply Llama2c.Main.BuildTokenizerSampler.siteFactsOfOrdinary
    intro pc mem
    rw [rip]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> decide
  refine ⟨?_,mainRequests resumed,mainDecode endAg resumed,mainWrites endAg resumed frame,fun no => (no stop).elim,?_⟩
  · refine ⟨?_,?_,?_,?_,?_⟩
    · refine ⟨[],⟨by simp,by simp,fun _ => ?_⟩,by simp⟩
      simpa only [finish,List.append_assoc,List.map_nil] using paid.closed
    · refine ⟨p ++ [.run i],[],J,ChatCallSite.tail.afterFixed r.visits,ChatCallSite.tail.afterVisits r.visits,(List.append_nil _).symm,?_,?_⟩
      · simpa only [finish,List.append_assoc] using paid.selected
      · intro e z rest eq lt
        have le := (show z <+: ds ++ (p ++ [.run i]) ++ [] from ⟨_,eq.symm⟩).length_le
        simp only [List.append_nil] at le
        omega
    · simpa only [finish,List.append_assoc] using pages
    · simpa only [finish,List.append_assoc] using sites
    · intro out' reached
      have eq := reached.thread_eq resumed
      have vals : out'.values = out.values := Vector.toArray_inj.mp
        (congrArg (fun th : Thread KernelData => th.cursor.scope.toArray) eq)
      have mem : out'.store = out.store := congrArg (fun th : Thread KernelData => th.cursor.store) eq
      have other : Public.MainFrame (heapEnv l) l.ports.model 0x418078 J out' t sorted := by
        exact frameOfValues frame vals mem
      exact ⟨⟨J,t,sorted,other,by simpa only [finish,List.append_assoc] using paid.selected.1,budget⟩,
        by simpa only [finish,List.append_assoc] using paid.closed⟩
  · exact .inl (by simpa only [finish,List.append_assoc] using And.intro ordinary paid.closed)

end PushBody

/-- Build the main handoff for the closed final-free heap and log. -/
theorem tailPoint {l ds H} (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds)) : TailPoint l ds H := PushBody.tail cut here

end ProvableZdr.Llama2c.Parts.Heap
