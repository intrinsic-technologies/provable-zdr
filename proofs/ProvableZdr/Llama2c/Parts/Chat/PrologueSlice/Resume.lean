import ProvableZdr.Llama2c.Parts.Chat.PrologueSlice.Timers
import ProvableZdr.Llama2c.Parts.Chat.PrologueSlice.Span
import ProvableZdr.Llama2c.Parts.Chat.PrologueSlice.Paths
import ProvableZdr.Llama2c.Main.Cleanup.HeapKernel

namespace ProvableZdr.Llama2c.Parts.Chat.PrologueSlice
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior

theorem extendReplies {l start mid now rs} (front : NativeReplies l start mid [])
    (tail : NativeReplies l mid now rs) : NativeReplies l start now rs := by
  induction tail with
  | start => exact front
  | step _ d ih => exact ih.step d

private theorem firstCap : paidPageCap [4608,256000] 0 ≤ chatPageCap 512 := by decide

theorem afterToken {l ds H base x o J rs} (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds)) (locality : ChatPureLocal)
    (prefix_ : Prefix l ds base [] x) (run : Running x l.tid (Alloc.resumed o.values o.store mainCaller))
    (paid : ChatPaid l ds (ds ++ base) J [4608,256000] 0) (hist : NativeReplies l ds (ds ++ base) rs)
    (trace : Public.history.holds rs)
    (hp : HeapPost (Alloc.heap (chatCaller (atPrefix l ds)) (heapEnv l) H 0x418078
      (chatCheckpoint (atPrefix l ds)) (chatAllocationKeep (atPrefix l ds))) o J)
    (live : BytesKept (Alloc.stored (chatCaller (atPrefix l ds))) o.store H.allocs)
    (result : (word o.values 0 = 0 ∧ J.allocs = H.allocs) ∨ NewAlloc (heapEnv l) o.store H J (word o.values 0) 4608) :
    NativeSlice l ds H base x := by
  let c := chatCaller (atPrefix l ds)
  let a := chatActivationAt l ds H
  have ent := chatEntryAtCut cut here a.persistent a.exit a.fault
  obtain ⟨v,path,keep,df,_⟩ := guidePath hp.returns ent.steps ent.system
    (Alloc.stackAfter ent.room ent.code ent.heap hp ent.apart).1 hp.sys.files
  apply leg cut locality prefix_ run path (by intro h; cases h) paid firstCap hist
  intro turns y m h active times history
  obtain ⟨k,shift,store⟩ := guideTimers c o times
  let out := {o with store := k}
  obtain ⟨post,kept,allocs⟩ := postTimers hp live result shift
  have arrived := atGuide (o := out) cut here trace post kept allocs keep df
  have running : Running y l.tid (Alloc.guide v (Alloc.bufferSaved c out) mainCaller) := store ▸ active
  have mem := (running_relation h.agrees running).store
  have persist := (ChatPersistent.afterAlloc cut here arrived).1
  have zero := (ChatPersistent.afterAlloc_mainHeap cut here arrived).2
  have inv := arrived.invariant
  rw [show (Alloc.guide v (Alloc.bufferSaved c out) mainCaller).cursor.store = Alloc.bufferSaved c out from rfl] at mem
  have paid' := travelPaid cut paid h.ordinary (h.atX ▸ mem ▸ inv)
  refine .inr ⟨.first,out,J,rs,v,arrived,running,⟨?_,?_⟩⟩
  · exact ⟨by simpa only [List.append_assoc] using h.exhausted,
      by simpa only [List.append_assoc] using h.atX,h.agrees,h.phys,mem ▸ persist,
      ⟨rs,by simpa only [List.append_assoc] using history,trace⟩⟩
  · exact ⟨0,Nat.zero_le _,by simpa only [show loopFixed 0 = [4608,256000] by decide,List.append_assoc] using paid',⟨fun _ => mem ▸ zero,fun _ => rfl⟩⟩

/-- The public RET supplies one output for both the original caller frame and the paid heap. -/
theorem resume {l ds H entry x k p z active u out i y rs J}
    (cut : CutState l .chat ds H) (here : Here Concrete.carry l .chat (atPrefix l ds))
    (locality : ChatPureLocal)
    (history : NativeReplies l ds entry [])
    (shift : TimersExpired (Alloc.stored (chatCaller (atPrefix l ds))) (Alloc.stored {chatCaller (atPrefix l ds) with mem := k}))
    (root : let c := {chatCaller (atPrefix l ds) with mem := k}
      ChatBody l ds (ds ++ p) z (tokenRoot l entry x c H 0x418078
        (chatCheckpoint (atPrefix l ds)) (chatAllocationKeep (atPrefix l ds))) active)
    (run : Running z l.tid u) (ret : ReturnThread Img.image (Alloc.frames mainCaller) out u)
    (go : (linuxUserVM Img.image Img.instrs.knows).step z (.run i) = .next y [])
    (replies : NativeReplies l entry (ds ++ p) rs)
    (closed : ChatClosed l ds ((ds ++ p) ++ [.run i])
      (tokenRoot l entry x {chatCaller (atPrefix l ds) with mem := k} H 0x418078
        (chatCheckpoint (atPrefix l ds)) (chatAllocationKeep (atPrefix l ds))) out rs J) :
    NativeSlice l ds H (p ++ [.run i]) y := by
  let c := chatCaller (atPrefix l ds)
  let hc := Alloc.heap c (heapEnv l) H 0x418078 (chatCheckpoint (atPrefix l ds)) (chatAllocationKeep (atPrefix l ds))
  let a := chatActivationAt l ds H
  have ent := chatEntryAtCut cut here a.persistent a.exit a.fault
  obtain ⟨sp,selected,_⟩ := ent.heap.sys.space
  have hp := ProvableZdr.Llama2c.RunState.Machine.heapPostBeforeExpiries (c := hc) shift ⟨sp,selected⟩ closed.post
  have back := Alloc.back ent.room hp.returns mainCaller
  obtain ⟨_,_,_,_,walk⟩ := root.walked
  have ag := (walk root.inside).1.environment.1
  have endAg := ag.of_step Img.instrs.runRule go
  obtain ⟨_,actual,resumed,_⟩ := Img.instrs.run_step (ret.step.trans back) ag run i
  rw [go] at actual; cases actual
  have atY := (running_relation endAg resumed).store
  change out.store = y.machine.external at atY
  have endPath := rowPrefixNext root.inside.physical.1 (root.inside.physical.2.symm ▸ (step_next go).1)
  have physical := root.admitted.phys
  obtain ⟨_,_,atEntry⟩ := root.admitted.entered
  have before := root.physical (physical.toPhysicalFacts atEntry.current) root.inside
  have same := thread_step_store (ret.step.trans back)
  rw [(running_relation ag run).store,atY] at same
  have oldStore : Alloc.stored {c with mem := k} = x.machine.external := root.admitted.pre.1.holds.2.symm
  have safe : Spec.Llama2c.Safe l.initial y.machine l.tid l.ports := by
    apply safeBacking before.safe same
    have files : Ladder.FileSystemUnchanged x.machine y.machine := by
      unfold Ladder.FileSystemUnchanged
      rw [←atY,←oldStore]
      exact closed.post.frame.files
    intro pg member off bound
    have initial := before.safe.files.1 ▸ member
    exact (files.2 pg (physical.safe.files.1 ▸ initial) off bound).trans
      ((physical.safe.files.2 pg initial off bound).trans (before.safe.files.2 pg initial off bound).symm)
  have kernel := Llama2c.Main.Cleanup.kernelAfterHeap (z := y.machine) physical.kernel atEntry.current
    root.admitted.pre.1.inv.1 root.admitted.env oldStore atY.symm closed.post
  have alone : TaskAlone (Alloc.stored {c with mem := k}) l.tid := oldStore ▸ physical.only
  have only := closed.post.frame.kernel.taskAlone alone
  have now : Prefix l ds (p ++ [.run i]) [] y := Prefix.start
    (by simpa only [List.append_assoc] using endPath.1) (by simpa only [List.append_assoc] using endPath.2)
    ⟨safe,pipeFrameBacking before.pipe same,kernel,by change TaskAlone y.machine.external _; rw [←atY]; exact only⟩ endAg
  apply afterToken cut here locality now resumed
    (by simpa only [List.append_assoc,tokenRoot,ChatCallSite.afterFixed,ChatCallSite.afterVisits,ite_false,reduceCtorEq] using closed.paid)
    (by simpa only [List.append_assoc,replyAfter] using (extendReplies history replies).step (.run i))
    closed.trace.allowed hp (ProvableZdr.Llama2c.RunState.Machine.bytesBeforeExpiries shift closed.memory.1) closed.memory.2

end ProvableZdr.Llama2c.Parts.Chat.PrologueSlice
