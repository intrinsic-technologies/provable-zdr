import ProvableZdr.Llama2c.Calls.Transformer.Contract
import ProvableZdr.Llama2c.Calls.Segments

namespace ProvableZdr.Llama2c.Calls.Transformer
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.build_transformer
set_option maxRecDepth 18000

private theorem taskPushed (c : Call) {tid : Tid} (e : CallsTaskEntry c.mem tid) : CallsTaskEntry (pushed c) tid := by
  obtain ⟨_,a⟩ := memStore_kernel_eq c.mem (c.rsp-8) (word c.args 3)
  obtain ⟨_,b⟩ := memStore_kernel_eq (memStore c.mem (c.rsp-8) (word c.args 3)) (c.rsp-16) (0x4021c8 : BitVec 64)
  unfold pushed
  rw [b,a]
  exact e.of_tasks rfl rfl

private theorem history {α : Type} (obs : KernelState → Decision → List α) (acc : List α) (r s : Replies) :
    (acc ++ callsObserved obs r) ++ callsObserved obs s = acc ++ callsObserved obs (r++s) := by
  simp [callsObserved,List.flatMap_append]

private theorem tailEnd {R M : CallsSpec true} (c : Activation R M) (ready : Ready R M c) {s tid K α}
    {obs : KernelState → Decision → List α} {acc a u} (o : Out) (r : Replies) (read : R.post c.reader o r)
    (h : CallsEnd Img.image M (c.allocator o) s tid obs (acc++callsObserved obs r) a u K) :
    CallsEnd Img.image (spec R M) c s tid obs acc a u K := by
  rcases h with ((⟨F,v,rs,hf,last,stk,out,post,rfl⟩ | ⟨st,rs,he,rfl⟩) | ⟨cert,rs,failed,rfl⟩)
  · have abi := (ready.resume o r read).1.returned (ready.allocatorABI o r read v rs post)
    exact CallsEnd.of_returnThread ⟨F,hf,last,stk,out⟩ ⟨abi,o,r,rs,read,post,rfl⟩ (history obs acc r rs)
  · exact .inl (.inr ⟨st,r++rs,.inr ⟨o,r,rs,read,he,rfl⟩,history obs acc r rs⟩)
  · exact .inr ⟨imageFaultEvidence ready.allocatorMap cert,r++rs,.inr ⟨o,r,rs,read,failed,rfl⟩,history obs acc r rs⟩

/-- Compose read_checkpoint with the allocator tail call under the caller's
actual frames, including every admitted reply, expiry and certified fault. -/
theorem contract {R M : CallsSpec true} (read : SatisfiesCalls Img.image "read_checkpoint" R)
    (alloc : SatisfiesCalls Img.image "malloc_run_state" M) :
    SatisfiesCalls Img.image "build_transformer" (spec R M) := by
  intro limit
  let nr := callsBudget Img.image "read_checkpoint" R limit
  let nm := callsBudget Img.image "malloc_run_state" M limit
  refine ⟨9+(nr+((4+nm)+1)),?_⟩
  intro c v m size hp frames
  obtain ⟨⟨rfl,rfl⟩,ready⟩ := hp
  change max (R.size c.reader) c.allocatorLimit ≤ limit at size
  obtain ⟨rBound,mBound⟩ := Nat.max_le.mp size
  obtain ⟨t,entry,run⟩ := Calls.budget read limit c.reader _ _ rBound ready.read (readStack frames)
  refine ⟨start c.caller frames,enter ..,?_⟩
  intro K L tid current alone α obs acc
  have task : CallsTaskEntry c.caller.mem tid := ⟨current,alone⟩
  have incoming := taskPushed c.caller task
  have child := run K L tid incoming.current incoming.alone α obs acc
  have call := checkpointCall c.caller frames ready.save ready.push
  rw [entry] at call
  have firstSteps : StepsN Img.image 9 (start c.caller frames) t := StepsN.of_blockStep (F := ir Img.place_build_transformer) lookup call
  apply CallsInvariant.steps (fun loc => loc.enterFn (enter c.caller frames)) firstSteps
  have store : t.cursor.store = pushed c.caller := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr entry)
  apply Calls.resumeOrStop child (store ▸ incoming)
  · intro o rs post e
    obtain ⟨back,pre,cost⟩ := ready.resume o rs post
    have tag := back.returns.1.trans (congrArg (fun addr : BitVec 64 => some (⟨64,addr⟩ : Value)) (readerPC _ ready.push))
    refine ⟨resume o frames,hardwareReturn o frames tag,?_⟩
    obtain ⟨u,entered,next⟩ := Calls.budget alloc limit (c.allocator o) _ _ (Nat.le_trans cost mBound) pre frames
    have tail := allocatorTail o frames (back.sp ▸ back.readable)
    rw [entered] at tail
    have path : StepsN Img.image 4 (resume o frames) u := StepsN.of_blockStep (F := ir Img.place_build_transformer) lookup tail
    apply CallsInvariant.steps (fun loc => loc "build_transformer" _ 1 _ lookup rfl) path
    exact Calls.mapEnd (next K L tid e.current e.alone α obs (acc++callsObserved obs rs))
      (fun _ _ h => tailEnd c ready o rs post h)
  · intro u rs ended terminal
    exact .inl (.inr ⟨ended,rs,.inl terminal,rfl⟩)
  · intro u rs cert failed
    exact .inr ⟨imageFaultEvidence ready.readerMap cert,rs,.inl failed,rfl⟩

end ProvableZdr.Llama2c.Calls.Transformer
