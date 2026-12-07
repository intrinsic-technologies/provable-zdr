import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFdopenInit
import ProvableZdr.Llama2c.Musl.Stdio.FopenTimerAccepted

namespace ProvableZdr.Llama2c.ReadCheckpoint

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio StackWords Mallocng ScratchDepth Fopen

private theorem bothExpiries {a b c} (h : TimersExpired a b) (after_ : TimersExpired b c) : TimersExpired a c := by
  induction h with
  | refl => exact after_
  | expire tm hf ht hs _ ih => exact .expire tm hf ht hs (ih after_)

/-- Native events following the particular open reply and FILE malloc.
    The null branch records the cleanup of that descriptor. -/
def FileReturnLog (tid : Tid) (token : Bool) (e : Fopen.Event) (rs : List Fopen.Event)
    (o : Fdopen.Out) (replies : List Fopen.Event) : Prop :=
  (word o.values 0 = 0 ∧ ∃ close, Completed tid 3 (Fopen.fd token) 0 close ∧ replies = e :: rs ++ [close]) ∨
  (word o.values 0 ≠ 0 ∧ replies = e :: rs)

/-- From fdopen block 3 to the outer fopen RET, keeping the paid heap J and
    recording the cleanup close only when FILE allocation returned null. -/
theorem checkpointFopenReturnExact {K : Knows} {L : Lifting image K} {tid} {α : Type}
    (obs : KernelState → Decision → List α) (base : List α) (stack : List (Frame KernelData))
    {a : Fopen.Context} {regs m e inner v mid J rs}
    (h : Fopen.TimerReady a) (saved : Fopen.Saved a.caller regs)
    (mem : Fopen.ReplyMemory a.caller m) (opened : Fopen.TimerReply a tid e (Fopen.fd a.token) m)
    (child : Fopen.Child a.caller inner (Fopen.spilled regs m) a.token)
    (ready : Fdopen.TimerReady (a.wrap inner)) (outer : Fopen.OuterWords a.caller (a.wrap inner))
    (live : OpenEntry.Live inner true v) (df : v[22] = inner.args[22])
    (hp : HeapPost ((a.wrap inner).heap v) mid J 720)
    (trace : HeapTrace (OpenEntry.callMem inner true).current (FileHeap.rule tid) rs)
    (bytes : BytesKept (OpenEntry.callMem inner true) mid.store (a.wrap inner).H.allocs)
    (ans : (word mid.values 0 = 0 ∧ J.allocs = (a.wrap inner).H.allocs) ∨
      NewAlloc (a.wrap inner).E mid.store (a.wrap inner).H J (word mid.values 0) 1264) :
    CallsSegment L tid obs (fun acc t => ∃ nominal o replies,
      Fdopen.InitializedAt (a.wrap inner) mid nominal J ∧
      word o.values 0 = word nominal.values 0 ∧
      (word o.values 0 ≠ 0 → TimersExpired nominal.store o.store) ∧
      ReturnThread image stack o t ∧ (Fopen.timerSpec tid).post a o replies ∧
      FileReturnLog tid a.token e rs o replies ∧ acc = base ++ callsObserved obs replies)
      (263 + 16) ((base ++ obs e.1 e.2) ++ callsObserved obs rs)
      (Fdopen.block 3 Fn.__fdopen.b3 mid.values mid.store (Fopen.childFrame :: stack)) := by
  let context := a.wrap inner
  obtain ⟨nominal,path,abi,desc,init⟩ := checkpointFdopenInit ready live df hp ans
  have depth := (ready.heap v live df).stack.1
  have f := hp.frame
  have larger := widen_frame (c := context.heap v) (small := 720) (large := stackScratch)
    (m := mid.store) (H := J) ⟨f.mappings,f.bytes,f.files,f.kernel⟩ depth (by decide)
  have wide : HeapPost (context.heap v) mid J := {hp with frame := ⟨larger.mappings,larger.bytes,larger.files,larger.kernel⟩}
  have outcome : Fdopen.Outcome context nominal tid rs := ⟨abi,trace,desc,v,mid,J,live,wide,bytes,init⟩
  let frames := Fopen.childFrame :: stack
  let prior := (base ++ obs e.1 e.2) ++ callsObserved obs rs
  have initial : CallsSegment L tid obs (fun acc t => acc = prior ∧ ∃ k,
      TimersExpired nominal.store k ∧ ReturnThread image frames {nominal with store := k} t)
      263 prior (Fdopen.block 3 Fn.__fdopen.b3 mid.values mid.store frames) := by
    apply CallReturn.segmentReturning path rfl frames (fun loc => loc "__fdopen" _ 3 _ Fdopen.lookup rfl)
    exact fun u k expired ret => ⟨rfl,k,expired,ret⟩
  apply initial.thenNext (b := 16)
  rintro _ t ⟨rfl,k,expired,returned⟩
  let actual := {nominal with store := k}
  have post : (Fdopen.timerSpec tid).post context actual rs := ⟨nominal,outcome,expired,rfl⟩
  have physical := fdopenTimerFrame outer ready post
  obtain ⟨_,_,write,_⟩ := geom h.layout h.errno saved mem
  have push := KeptBytes.store m (word regs 4-8) normPC
  apply CallsStep.step (returned.step.trans (child.resume physical.2.2.2.1 (push.writable write) stack))
  by_cases zero : word actual.values 0 = 0
  · apply failedTimerTail stack child rfl outer ready a.fdEq post h.ret zero
    intro close start nominalClose o t expiredClose record phase effect table returned null_ clear history popped
    refine ⟨nominal,o,e::rs++[close],init,null_.trans zero.symm,(fun ne => (ne null_).elim),popped,⟨returned,clear,?_⟩,.inl ⟨null_,close,record,rfl⟩,?_⟩
    · exact .failed opened saved child post zero ⟨record,⟨start,expiredClose,phase⟩,effect,table⟩ null_ history
    · simp [prior,callsObserved,List.flatMap_append,List.append_assoc]
  · apply CallsSegment.mono (n := 10) _ (by decide)
    apply openedTimerTail stack child rfl outer ready post h.ret zero
    intro o t returned result clear history popped
    refine ⟨nominal,o,e::rs,init,result,(fun _ => bothExpiries expired history),popped,⟨returned,clear,?_⟩,.inr ⟨fun z => zero (result.symm.trans z),rfl⟩,?_⟩
    · exact .opened opened saved child post zero result history
    · simp [prior,callsObserved,List.append_assoc]

/-- From fdopen block 3 to the outer fopen RET, keeping the paid heap J and
    recording the cleanup close only when FILE allocation returned null. -/
theorem checkpointFopenReturn {K : Knows} {L : Lifting image K} {tid} {α : Type}
    (obs : KernelState → Decision → List α) (base : List α) (stack : List (Frame KernelData))
    {a : Fopen.Context} {regs m e inner v mid J rs}
    (h : Fopen.TimerReady a) (saved : Fopen.Saved a.caller regs)
    (mem : Fopen.ReplyMemory a.caller m) (opened : Fopen.TimerReply a tid e (Fopen.fd a.token) m)
    (child : Fopen.Child a.caller inner (Fopen.spilled regs m) a.token)
    (ready : Fdopen.TimerReady (a.wrap inner)) (outer : Fopen.OuterWords a.caller (a.wrap inner))
    (live : OpenEntry.Live inner true v) (df : v[22] = inner.args[22])
    (hp : HeapPost ((a.wrap inner).heap v) mid J 720)
    (trace : HeapTrace (OpenEntry.callMem inner true).current (FileHeap.rule tid) rs)
    (bytes : BytesKept (OpenEntry.callMem inner true) mid.store (a.wrap inner).H.allocs)
    (ans : (word mid.values 0 = 0 ∧ J.allocs = (a.wrap inner).H.allocs) ∨
      NewAlloc (a.wrap inner).E mid.store (a.wrap inner).H J (word mid.values 0) 1264) :
    CallsSegment L tid obs (fun acc t => ∃ nominal o replies,
      Fdopen.InitializedAt (a.wrap inner) mid nominal J ∧
      word o.values 0 = word nominal.values 0 ∧
      (word o.values 0 ≠ 0 → TimersExpired nominal.store o.store) ∧
      ReturnThread image stack o t ∧ (Fopen.timerSpec tid).post a o replies ∧
      acc = base ++ callsObserved obs replies)
      (263 + 16) ((base ++ obs e.1 e.2) ++ callsObserved obs rs)
      (Fdopen.block 3 Fn.__fdopen.b3 mid.values mid.store (Fopen.childFrame :: stack)) := by
  apply Calls.mapEnd (checkpointFopenReturnExact obs base stack h saved mem opened child ready outer live df hp trace bytes ans)
  rintro _ _ ⟨n,o,rs,init,same,time,ret,post,_,acc⟩
  exact ⟨n,o,rs,init,same,time,ret,post,acc⟩

end ProvableZdr.Llama2c.ReadCheckpoint
