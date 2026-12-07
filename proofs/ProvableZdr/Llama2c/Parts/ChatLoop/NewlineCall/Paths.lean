import ProvableZdr.Llama2c.Parts.ChatLoop.NewlineCall.Invoke
import ProvableZdr.Llama2c.Parts.ChatLoop.NewlineCall.Overflow

namespace ProvableZdr.Llama2c.Parts.ChatLoop.NewlineCall
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat NativePrompt Img Output PipeWrite
open NewlineCall Overflow
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem firstPath {l ds J p phase}
    (pure : PureTransport l ds) (body : Probe l ds)
    (ent : FileEntry .newline l (atPrefix l ds) J p phase)
    (trigger : Putchar.line p ∨ Putchar.pos p = Putchar.last p)
    (send : ∀ c, Putchar.Tail p c → Overflow.flush c)
    (target : field p.mem stdout 72 64 = link "__stdout_write") :
    Callee .output l ds J "putchar" p (FileReturn .newline l (atPrefix l ds) J p phase) := by
  obtain ⟨sp, epoch, h, pack, resultPost⟩ := NewlineCall.firstRoom ent trigger send target
  let a : FirstProbe.Context := ⟨p,l,sp,epoch⟩
  change FirstPutchar.Room a at h
  intro visits turns state stack current cur hs tie en run
  obtain ⟨t,c,v,inner,start,outer,live,child,call⟩ := putcharToWriter true [] h.toSlowRoom (by
    intro c tail
    have room := h.overflow c tail
    exact ⟨room.entry,room.allowed,room.send,room.target⟩)
  have room := h.overflow c outer
  have ready := room.callback v inner live child
  obtain ⟨u,entered⟩ : ∃ u, Thread.enterFn image "__stdout_write" inner.args inner.mem (Overflow.writeFrames []) = some u := by
    rw [Thread.enterFn_of_func StdoutWrite.lookup]; exact ⟨_, rfl⟩
  have route := call u entered
  have entryDF := Output.Direction.toChild start entered route
  apply scope
  apply callbackPrefix pure cur hs en run start entered route (by decide : "putchar" ∈ functions) (by intro b; trivial)
  intro q y k here records time called liveRun
  have stackOK : ChatStack (Overflow.writeFrames stack) := by
    apply Frames.chatStack (inside := Overflow.writeFrames []) _ hs
    intro fr mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨_, _, _, rfl, by decide, by trivial⟩
  obtain ⟨persist, stdio⟩ := pack c v inner outer live child
  have rsp : inner.rsp = mainBase (atPrefix l ds) + 968 - BitVec.ofNat 64 3392 := by
    rw [child.stack]; unfold Overflow.childSlot StackWords.slot; rw [outer.stack,ent.rsp]; exact bv_sub_sub_ps _ 3360 32
  have guard := ReturnGuard.overflowWriter child ((Overflow.setupFrame c).writable (room.entry.room.write 4 (by decide))) stack
  have file := child.file.trans outer.file
  have window := WriterWindow.ofEntry persist stdio rsp
  apply NativePrompt.bind (mid := Chunk .output l ds J visits _) _ (fun part => part)
  obtain ⟨scratch, credit⟩ := probeFunds window file ready
  apply probeThen body here records ready file scratch credit time stackOK guard called liveRun
  intro q' z mid rs retThread hist post ret running cursor
  obtain ⟨probeBefore,m,deep,before,answers,raw,kernel,probed,_,sub,log,answer,boundary⟩ := FirstProbe.boundary ready post
  obtain ⟨back,native,ep,abi,value,store,timers⟩ := putcharAfterWriterFrame stack outer room.entry live child
    (outer.memory ▸ h.timers) boundary (room.saved v inner live child probeBefore m deep probed sub) (room.byte v inner live child probeBefore m deep probed sub)
  have outDF := Compute.Forward.Run.returnedDF ProvableZdr.Llama2c.Basic.Direction.frozen Overflow.lookup
    (b:=9) (body:=Fn.__overflow.b9 place___overflow) rfl ep
  have midDF : mid.values[22]=inner.args[22] := post.2.1
  apply finalReturn pure cursor (by simpa only [List.nil_append] using hist) ep (by decide : "__overflow" ∈ functions)
    (by trivial) rfl hs tie abi (Thread.Outcome.next.inj (back.symm.trans ret)) running
  intro k elapsed
  apply resultPost _ rs
  exact ⟨abi,outDF.trans (midDF.trans entryDF),c,v,inner,mid,before,answers,raw,
        kernel,outer,live,child,post,log,answer,value,store ▸ elapsed,timers.afterExpiry elapsed⟩

theorem regularPath {l ds J p phase}
    (pure : PureTransport l ds) (body : Writer l ds)
    (ent : FileEntry .newline l (atPrefix l ds) J p phase)
    (trigger : Putchar.line p ∨ Putchar.pos p = Putchar.last p)
    (send : ∀ c, Putchar.Tail p c → Overflow.flush c)
    (target : field p.mem stdout 72 64 = link "__stdio_write") :
    Callee .output l ds J "putchar" p (FileReturn .newline l (atPrefix l ds) J p phase) := by
  obtain ⟨sp, epoch, h, pack, resultPost⟩ := NewlineCall.regularRoom ent trigger send target
  let a : Output.FileCall := ⟨⟨p,1,l.ports.sink,sp,l.tid⟩,epoch⟩
  change RegularPutchar.Room a at h
  intro visits turns state stack current cur hs tie en run
  obtain ⟨t,c,v,inner,start,outer,live,child,call⟩ := putcharToWriter false [] h.toSlowRoom (by
    intro c tail
    have room := h.overflow c tail
    exact ⟨room.entry,room.allowed,room.send,room.target⟩)
  have room := h.overflow c outer
  have ready := room.callback v inner live child
  obtain ⟨u,entered⟩ : ∃ u, Thread.enterFn image "__stdio_write" inner.args inner.mem (Overflow.writeFrames []) = some u := by
    rw [Thread.enterFn_of_func WriteRequest.lookup]; exact ⟨_, rfl⟩
  have route := call u entered
  have entryDF := Output.Direction.toChild start entered route
  apply scope
  apply callbackPrefix pure cur hs en run start entered route (by decide : "putchar" ∈ functions) (by intro b; trivial)
  intro q y k here records time called liveRun
  have stackOK : ChatStack (Overflow.writeFrames stack) := by
    apply Frames.chatStack (inside := Overflow.writeFrames []) _ hs
    intro fr mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨_, _, _, rfl, by decide, by trivial⟩
  obtain ⟨persist, stdio⟩ := pack c v inner outer live child
  have rsp : inner.rsp = mainBase (atPrefix l ds) + 968 - BitVec.ofNat 64 3392 := by
    rw [child.stack]; unfold Overflow.childSlot StackWords.slot; rw [outer.stack,ent.rsp]; exact bv_sub_sub_ps _ 3360 32
  have guard := ReturnGuard.overflowWriter child ((Overflow.setupFrame c).writable (room.entry.room.write 4 (by decide))) stack
  have file := child.file.trans outer.file
  have window := WriterWindow.ofEntry persist stdio rsp
  apply NativePrompt.bind (mid := Chunk .output l ds J visits _) _ (fun part => part)
  apply writerThen body here records ready file (creditOfWindow window (by decide) (by decide) ready) time stackOK guard called liveRun
  intro q' z mid rs retThread hist post ret running cursor
  obtain ⟨before,answers,raw,kernel,log,answer,boundary⟩ := writerBoundaryAtReturn post ready.scratch
  obtain ⟨back,native,ep,abi,value,store,timers⟩ := putcharAfterWriter stack outer room.entry live child
    (outer.memory ▸ h.timers) boundary (room.saved v inner live child) (room.byte v inner live child)
  have outDF := Compute.Forward.Run.returnedDF ProvableZdr.Llama2c.Basic.Direction.frozen Overflow.lookup
    (b:=9) (body:=Fn.__overflow.b9 place___overflow) rfl ep
  have midDF : mid.values[22]=inner.args[22] := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,df⟩ := post; exact df
  apply finalReturn pure cursor (by simpa only [List.nil_append] using hist) ep (by decide : "__overflow" ∈ functions)
    (by trivial) rfl hs tie abi (Thread.Outcome.next.inj (back.symm.trans ret)) running
  intro k elapsed
  apply resultPost _ rs
  exact ⟨abi,outDF.trans (midDF.trans entryDF),c,v,inner,mid,before,answers,raw,
        kernel,outer,live,child,post,log,answer,value,store ▸ elapsed,timers.afterExpiry elapsed⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.NewlineCall
