import ProvableZdr.Llama2c.Parts.ChatLoop.NewlineCall.Invoke
import ProvableZdr.Llama2c.Parts.ChatLoop.FlushCall.Pending

namespace ProvableZdr.Llama2c.Parts.ChatLoop.FlushCall
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat NativePrompt Img Output PipeWrite
open NewlineCall Fflush
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem firstPath {l ds J p phase}
    (pure : PureTransport l ds) (body : Probe l ds)
    (ent : FileEntry .flush l (atPrefix l ds) J p phase)
    (dirty : ¬ Fflush.drained p.mem (Fflush.fp p))
    (target : field p.mem (Fflush.fp p) 72 64 = link "__stdout_write") :
    Callee .output l ds J "fflush" p (FileReturn .flush l (atPrefix l ds) J p phase) := by
  obtain ⟨sp, epoch, h, pack, resultPost⟩ := FlushCall.firstRoom ent dirty target
  let a : FirstProbe.Context := ⟨p,l,sp,epoch⟩
  change FirstFlush.Room a at h
  intro visits turns state stack current cur hs tie en run
  obtain ⟨t,x,inner,start,xr,child,call⟩ := flushToWriter true [] h.entry h.pending h.target
  have ready := h.callback x inner xr child
  obtain ⟨u,entered⟩ : ∃ u, Thread.enterFn image "__stdout_write" inner.args inner.mem (Fflush.writeFrames []) = some u := by
    rw [Thread.enterFn_of_func StdoutWrite.lookup]; exact ⟨_, rfl⟩
  have route := call u entered
  have entryDF := Output.Direction.toChild start entered route
  apply scope
  apply callbackPrefix pure cur hs en run start entered route (by decide : "fflush" ∈ functions) (by intro b; trivial)
  intro q y k here records time called liveRun
  have stackOK : ChatStack (Fflush.writeFrames stack) := by
    apply Frames.chatStack (inside := Fflush.writeFrames []) _ hs
    intro fr mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨_, _, _, rfl, by decide, by trivial⟩
  obtain ⟨persist, stdio⟩ := pack x inner xr child
  have rsp : inner.rsp = mainBase (atPrefix l ds) + 968 - BitVec.ofNat 64 3392 := by
    rw [child.stack]; unfold Fflush.childSlot StackWords.slot; change p.rsp - 32 = _; rw [ent.rsp]; bv_omega
  have guard := ReturnGuard.flushWriter child ((Fflush.pushFrame p).writable (h.entry.room.write 4 (by decide))) stack
  have file : word inner.args 7 = stdout := child.file.trans ent.arg
  have window := WriterWindow.ofEntry persist stdio rsp
  apply NativePrompt.bind (mid := Chunk .output l ds J visits _) _ (fun part => part)
  obtain ⟨scratch, credit⟩ := probeFunds window file ready
  apply probeThen body here records ready file scratch credit time stackOK guard called liveRun
  intro q' z mid rs retThread hist post ret running cursor
  obtain ⟨probeBefore,m,deep,before,answers,raw,kernel,probed,_,sub,log,answer,boundary⟩ := FirstProbe.boundary ready post
  obtain ⟨back,native,ep,abi,result,timers⟩ := flushAfterWriterFrame stack h.entry h.ret xr child h.timers h.read
    boundary (h.saved x inner xr child probeBefore m deep probed sub) (h.cursors x inner xr child probeBefore m deep probed sub)
  have outDF := Compute.Forward.Run.returnedDF ProvableZdr.Llama2c.Basic.Direction.frozen Fflush.lookup
    (b:=4) (body:=Fn.fflush.b4 place_fflush) rfl ep
  have midDF : mid.values[22]=inner.args[22] := post.2.1
  apply finalReturn pure cursor (by simpa only [List.nil_append] using hist) ep (by decide : "fflush" ∈ functions)
    (by trivial) rfl hs tie abi (Thread.Outcome.next.inj (back.symm.trans ret)) running
  intro k elapsed
  apply resultPost _ rs
  exact ⟨abi,outDF.trans (midDF.trans entryDF),x,inner,mid,native,before,answers,raw,
        kernel,xr,child,post,log,answer,result,rfl,elapsed,timers.afterExpiry elapsed⟩

theorem regularPath {l ds J p phase}
    (pure : PureTransport l ds) (body : Writer l ds)
    (ent : FileEntry .flush l (atPrefix l ds) J p phase)
    (dirty : ¬ Fflush.drained p.mem (Fflush.fp p))
    (target : field p.mem (Fflush.fp p) 72 64 = link "__stdio_write") :
    Callee .output l ds J "fflush" p (FileReturn .flush l (atPrefix l ds) J p phase) := by
  obtain ⟨sp, epoch, h, pack, resultPost⟩ := FlushCall.regularRoom ent dirty target
  let a : Output.FileCall := ⟨⟨p,1,l.ports.sink,sp,l.tid⟩,epoch⟩
  change RegularFlush.Room a at h
  intro visits turns state stack current cur hs tie en run
  obtain ⟨t,x,inner,start,xr,child,call⟩ := flushToWriter false [] h.entry h.pending h.target
  have ready := h.callback x inner xr child
  obtain ⟨u,entered⟩ : ∃ u, Thread.enterFn image "__stdio_write" inner.args inner.mem (Fflush.writeFrames []) = some u := by
    rw [Thread.enterFn_of_func WriteRequest.lookup]; exact ⟨_, rfl⟩
  have route := call u entered
  have entryDF := Output.Direction.toChild start entered route
  apply scope
  apply callbackPrefix pure cur hs en run start entered route (by decide : "fflush" ∈ functions) (by intro b; trivial)
  intro q y k here records time called liveRun
  have stackOK : ChatStack (Fflush.writeFrames stack) := by
    apply Frames.chatStack (inside := Fflush.writeFrames []) _ hs
    intro fr mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨_, _, _, rfl, by decide, by trivial⟩
  obtain ⟨persist, stdio⟩ := pack x inner xr child
  have rsp : inner.rsp = mainBase (atPrefix l ds) + 968 - BitVec.ofNat 64 3392 := by
    rw [child.stack]; unfold Fflush.childSlot StackWords.slot; change p.rsp - 32 = _; rw [ent.rsp]; bv_omega
  have guard := ReturnGuard.flushWriter child ((Fflush.pushFrame p).writable (h.entry.room.write 4 (by decide))) stack
  have file : word inner.args 7 = stdout := child.file.trans ent.arg
  have window := WriterWindow.ofEntry persist stdio rsp
  apply NativePrompt.bind (mid := Chunk .output l ds J visits _) _ (fun part => part)
  apply writerThen body here records ready file (creditOfWindow window (by decide) (by decide) ready) time stackOK guard called liveRun
  intro q' z mid rs retThread hist post ret running cursor
  obtain ⟨before,answers,raw,kernel,log,answer,boundary⟩ := writerBoundaryAtReturn post ready.scratch
  obtain ⟨back,native,ep,abi,result,timers⟩ := flushAfterWriter stack h.entry h.ret xr child h.timers h.read
    boundary (h.saved x inner xr child) (h.cursors x inner xr child)
  have outDF := Compute.Forward.Run.returnedDF ProvableZdr.Llama2c.Basic.Direction.frozen Fflush.lookup
    (b:=4) (body:=Fn.fflush.b4 place_fflush) rfl ep
  have midDF : mid.values[22]=inner.args[22] := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,df⟩ := post; exact df
  apply finalReturn pure cursor (by simpa only [List.nil_append] using hist) ep (by decide : "fflush" ∈ functions)
    (by trivial) rfl hs tie abi (Thread.Outcome.next.inj (back.symm.trans ret)) running
  intro k elapsed
  apply resultPost _ rs
  exact ⟨abi,outDF.trans (midDF.trans entryDF),x,inner,mid,native,before,answers,raw,
        kernel,xr,child,post,log,answer,result,rfl,elapsed,timers.afterExpiry elapsed⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.FlushCall
