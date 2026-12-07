import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempSpec

namespace ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- After printf_core returns, flush stderr to fd 2, restore the permanent
buffer and the saved error bit, and append the writer's actual event. -/
theorem tempFinish {dry body B} {a : FormatContext dry body} {d checked core mid rs}
    (reached : TempAt a d checked core) (h : TempChecked a.caller checked)
    (bodyPost : body.post (a.render core) mid rs) (f : FlushRoom a.caller core mid)
    {K : Knows} {L : Lifting image K} {tid} {α : Type} (obs : KernelState → Decision → List α)
    (acc : List α) (s : List (Frame KernelData)) (tasks : CallsTaskEntry mid.store tid) :
    CallsSegment L tid obs (CallsEnd (K:=K) image (tempSpec B body) a s tid obs acc) 107
      (acc++callsObserved obs rs) (block 8 Fn.vfprintf.b8 mid.values mid.store s) := by
  have witness := reached
  obtain ⟨_,_,_,_,real,bp,mem,_⟩ := witness
  obtain ⟨saved,err⟩ := tempSaved h.room h.saved
  have original := f.savedBuffer.trans ((congrArg (fun m => memLoad m (oldBuffer a.caller) 64) mem).trans (saved.trans h.buffer))
  have error := f.savedError.trans ((congrArg (fun m => memLoad m (errSlot a.caller) 32) mem).trans (err.trans h.error))
  have entry : FlushEntry a.caller mid.store := ⟨f.file,f.old,original ▸ h.nonnull,f.target,f.push⟩
  obtain ⟨inner,child,go⟩ := flushRoute real bp f.abi entry s
  obtain ⟨w,rfl,fd,ready,frame_,tls⟩ := f.callback inner child
  obtain ⟨u,en,game⟩ := WriteRequest.budget 0 w w.caller.args w.caller.mem (Nat.le_refl 0) ⟨rfl,rfl,ready⟩ (writeFrames s)
  obtain ⟨j,cost,steps⟩ := go u en
  obtain ⟨_,eq⟩ := (KeptBytes.store mid.store (coreSlot a.caller) writePC).eq
  have wm := child.memory.trans eq
  have same : CallsTaskEntry w.caller.mem tid := tasks.of_tasks (by rw [wm]) (by rw [wm])
  have ent := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr en)
  have tail_ : CallsSegment L tid obs (CallsEnd (K:=K) image (tempSpec B body) a s tid obs acc)
      (71+(28+1)) (acc++callsObserved obs rs) u := by
    apply Calls.resumeOrStop (b:=28) (game K L tid same.current same.alone α obs (acc++callsObserved obs rs)) (ent ▸ same)
    · intro after_ more wrote _
      have facts := wrote.boundary ready
      obtain ⟨ret,live,lock,val⟩ := child.resume f.push facts.1 s
      obtain ⟨file,rd,footer,savePtr,saveErr⟩ := postFlush child entry ready wrote frame_
      obtain ⟨o,last,abi,store,result⟩ := tempReturn live lock file rd footer
      refine ⟨_,ret,?_⟩
      apply CallReturn.segment last rfl s facts.2.2.1 (fun loc => loc "vfprintf" _ 11 _ lookup rfl)
      intro fin end_
      have win := f.window.linked child f.file f.linkApart
      have clean := unbuffered file (c:=a.caller)
      have held := (undoFrame a.caller file).trans (KeptBytes.store (unbuffer a.caller after_.store) (stream a.caller)
        (memLoad (unbuffer a.caller after_.store) (stream a.caller) 32 ||| memLoad (unbuffer a.caller after_.store) (errSlot a.caller) 32))
      obtain ⟨_,back⟩ := held.eq
      apply CallsEnd.of_returnThread end_ (rs:=rs++more)
      · refine ⟨abi,?_,?_,d,checked,core,mid,rs,w,after_,more,reached,bodyPost,child,fd,wrote,rfl,savePtr.trans original,saveErr.trans error,store,?_,h.stderr,win,store ▸ TempReadClosed child win ready wrote tls,ready,frame_,tls⟩
        · rwa [store,←savePtr.trans original]
        · rw [store,restored,back]; exact facts.2.2.1
        · rw [result,val]
      · simp [callsObserved,List.flatMap_append,List.append_assoc]
    · intro fin more stopped impossible; exact impossible.elim
    · intro fin more fault impossible; exact impossible.elim
  exact (CallsInvariant.steps (fun loc => loc "vfprintf" _ 8 _ lookup rfl) steps tail_).mono (by omega)

end ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
