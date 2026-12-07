import ProvableZdr.Llama2c.Main.Exit.CloseSaved
import ProvableZdr.Llama2c.Main.Exit.WriterSite

namespace ProvableZdr.Llama2c.Main.Exit
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.Musl LinuxUserProofs.VM
open Img Spec Composition Composition.CallLegs Musl.Stdio Exit.History Llama2c.Calls WriterCorridors
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

private theorem hardware {o : CFG.Output Value KernelData Reg.count} (tag : o.tag=some ⟨64,ExitFile.writePC⟩) :
    Thread.ret image callbackFrames o=.next (ExitFile.block 4 Fn.close_file.b4 o.values o.store outputFrames) := by
  rw [Thread.ret_call_of_accepts (by rw [tag]; decide : Frame.accepts (some ⟨64,ExitFile.writePC⟩) o.tag=true),
    Thread.enter_of_func ExitFile.lookup]; rfl

/-- The optional stdout wrapper pops the concrete callback link after the
    inner writer has returned, preserving the registers of close_file. -/
private theorem wrapperEpilogue {c parent outer} {o : CFG.Output Value KernelData Reg.count}
    (h : CloseSaved c parent outer o.store) (sp : word o.values 4=c.rsp-72) :
    ∃ final : CFG.Output Value KernelData Reg.count,
      Span 3 (StdoutWrite.block 6 Fn.__stdout_write.b6 o.values o.store callbackFrames)
        (ExitFile.block 4 Fn.close_file.b4 final.values final.store outputFrames) ∧
      word final.values 4 = c.rsp-40 ∧ CalleeSavedKept o.values final.values ∧ final.store=o.store := by
  have addr : Value.get 64 o.values[4]+24 = c.rsp-48 := by change word o.values 4+24=_; rw [sp]; bv_omega
  have rd : Readable o.store (c.rsp-48) 8 := h.area.window.readAt (k:=48) (by decide) (by decide)
  have low : ExitFile.writePC.toNat<Memory.userLimit := by decide
  have done_ : ∃ out, (StdoutWrite.block 6 Fn.__stdout_write.b6 o.values o.store []).blockStep image=.done out ∧
      out.tag=some ⟨64,ExitFile.writePC⟩ ∧ word out.values 4=c.rsp-40 ∧ CalleeSavedKept o.values out.values ∧ out.store=o.store := by
    rw [Thread.blockStep_enter StdoutWrite.lookup,Fn.__stdout_write.b6_eval,addr,h.link]
    simp only [rd,low,and_self,↓reduceIte,Thread.transfer_returned,Thread.ret_nil]
    refine ⟨_,rfl,rfl,?_,CalleeSavedKept.refl _,rfl⟩
    change Value.get 64 o.values[4]+32=c.rsp-40; change word o.values 4+32=_; rw [sp]; bv_omega
  obtain ⟨out,go,tag,sp',regs,store⟩ := done_
  exact ⟨out,outerBackSpan (ExecWithin.doneAt StdoutWrite.lookup go (by decide : (Fn.__stdout_write.counts 6).length≤2)) (hardware tag),sp',regs,store⟩

def writerDepth (wrapper : Bool) : Nat := if wrapper then 80 else 48
def writerLink (wrapper : Bool) : Ptr := if wrapper then 0x40f15a else ExitFile.writePC

theorem regularBack {c : ExitCall} {parent outer reg : Call} {v : Regs} {w m o} (wrapper : Bool) (h : CloseSaved c parent outer o.store)
    (osp : outer.rsp=c.rsp-32) (live : ExitFile.Live outer v)
    (sp : reg.rsp=c.rsp-BitVec.ofNat 64 (writerDepth wrapper)) (tag : reg.ret=writerLink wrapper)
    (saved : CalleeSavedKept v reg.args)
    (ret : reg.Returns o) (leg : ExecWithin image 39 (WriteRequest.block 12 Fn.__stdio_write.b12 w m []) o) :
    ∃ out : CFG.Output Value KernelData Reg.count,
      Span 43 (WriteRequest.block 12 Fn.__stdio_write.b12 w m (regularFrames wrapper))
        (ExitFile.block 4 Fn.close_file.b4 out.values out.store outputFrames) ∧ ExitFile.Live outer out.values ∧ out.store=o.store := by
  have regs {out : Regs} (rsp : word out 4 = c.rsp-40) (keep : CalleeSavedKept v out) : ExitFile.Live outer out := by
    refine ⟨?_,keep.1.trans live.pointer,keep.2.1.trans live.bp,keep.2.2.1.trans live.r12,
      keep.2.2.2.1.trans live.r13,keep.2.2.2.2.1.trans live.r14,keep.2.2.2.2.2.1.trans live.r15,
      keep.2.2.2.2.2.2.trans live.ctrl⟩
    rw [rsp,osp]; bv_omega
  have key := ret.1.trans (congrArg (fun p : Ptr => some (⟨64,p⟩ : Value)) tag)
  have endSP := ret.2.1.trans (congrArg (·+8) sp)
  cases wrapper with
  | false =>
    have sp' : word o.values 4 = c.rsp-40 := by change word o.values 4=c.rsp-48+8 at endSP; rw [endSP]; bv_omega
    exact ⟨o,(writeBackSpan false leg (hardware key)).mono (by decide),regs sp' (saved.trans ret.2.2),rfl⟩
  | true =>
    have sp' : word o.values 4 = c.rsp-72 := by change word o.values 4=c.rsp-80+8 at endSP; rw [endSP]; bv_omega
    obtain ⟨out,back,at_,held,store⟩ := wrapperEpilogue h sp'
    exact ⟨out,(writeBackSpan true leg (StdoutWrite.hardwareReturn o callbackFrames key)).trans back,
      regs at_ ((saved.trans ret.2.2).trans held),store⟩

theorem closeToStderr {c parent outer m before w v} (h : CloseSaved c parent outer m) (start : StaticStart c parent)
    (old : OutputMemory parent before) (live : Musl.Stdio.Exit.Live parent w)
    (child : Musl.Stdio.Exit.Child parent .output w before stdout outer) (active : ExitFile.Live outer v) :
    ∃ z, Musl.Stdio.Exit.Live parent z ∧ Span 7 (ExitFile.block 4 Fn.close_file.b4 v m outputFrames)
      (Musl.Stdio.Exit.block 7 Fn.__stdio_exit.b7 z m (stdioFrames [])) := by
  obtain ⟨u,branch,reg,_⟩ := ExitFile.readTest (m:=m) active h.access outputFrames
  rw [ite_eq_left h.consumed] at branch
  obtain ⟨o,done_,abi,store⟩ := ExitFile.finish h.footer reg
  have wr := old.view.writable (start.entry.room.write 2 (by decide))
  obtain ⟨last,_,back⟩ := child.resume live wr abi (stdioFrames [])
  obtain ⟨n,_,limit,path,last_⟩ := done_.under rfl outputFrames
  have tail : StepsLe image 3 _ (Musl.Stdio.Exit.block 7 Fn.__stdio_exit.b7 o.values o.store (stdioFrames [])) :=
    ⟨n+1,by omega,path.trans (.succ (last_.trans back) (.zero _))⟩
  have front := StepsLe.blockAt ExitFile.lookup branch (by decide : max 1 (Fn.close_file.counts 4).length ≤ 4)
  have span := closeBackSpan (front.trans tail)
  rw [store] at span
  exact ⟨o.values,last,span⟩

/-- The full return continuation for either physical writev invocation. -/
theorem regularAfter {l : Launch} {c parent outer reg before w v} (wrapper : Bool) (start : StaticStart c parent) (zero : c.code=0)
    (old : OutputMemory parent before) (parentLive : Musl.Stdio.Exit.Live parent w)
    (child : Musl.Stdio.Exit.Child parent .output w before stdout outer) (osp : outer.rsp=c.rsp-32)
    (fp : ExitFile.fp outer=stdout) (live : ExitFile.Live outer v) (initial : CloseSaved c parent outer reg.mem)
    (sp : reg.rsp=c.rsp-BitVec.ofNat 64 (writerDepth wrapper)) (ret : reg.ret=writerLink wrapper)
    (callee : CalleeSavedKept v reg.args) (file : WriteRequest.file reg=stdout)
    (fs : word reg.args 53=0x418078) (scratch : WriteRequest.Scratch reg) : AfterWriter l reg (regularFrames wrapper) 80 := by
  intro z regs o ag run travel kernel hs hb loop leg returned_ _
  have fr := replyKept initial.area sp (show 48≤writerDepth wrapper by cases wrapper <;> decide)
    (show writerDepth wrapper≤80 by cases wrapper <;> decide) file fs scratch hs hb loop returned_
  have end_ := initial.kept start osp fp fr
  obtain ⟨out,back,active,same⟩ := regularBack wrapper end_ osp live sp ret callee returned_.abi leg
  obtain ⟨x,keep,path⟩ := closeToStderr (same.symm ▸ end_) start old parentLive child active
  refine ((back.trans path).stream (suffix:=30) ?_ ag run travel kernel).weaken (by omega)
  intro y agrees running ready state space bytes
  have current := (same.symm ▸ end_ : CloseSaved c parent outer out.store).kept start osp fp (WriterKept.memory space bytes)
  exact finishStderr start zero agrees running ready state keep current.view current.stderr current.area

end ProvableZdr.Llama2c.Main.Exit
