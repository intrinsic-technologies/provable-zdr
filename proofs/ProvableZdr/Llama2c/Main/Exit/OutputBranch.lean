import ProvableZdr.Llama2c.Main.Exit.OutputDrained
import ProvableZdr.Llama2c.Main.Exit.ToStdout
import ProvableZdr.Llama2c.Main.Exit.WriterCorridors

namespace ProvableZdr.Llama2c.Main.Exit

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.Musl LinuxUserProofs.VM
open Img Spec Composition Composition.CallLegs Musl.Stdio Exit.History Llama2c.Calls WriterCorridors
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

/-- Physical entry to the actual installed stdout callback, including the
    caller registers and the two writable stack words below close_file. -/
structure OutputCall (c : ExitCall) (parent outer inner : Call) (first : Bool)
    (v : Regs) (t : Thread KernelData) : Prop where
  entry : OutputEntry c parent outer
  live : ExitFile.Live outer v
  writer : ExitFile.WriterChild outer v (ExitFile.pushed outer) inner
  dirty : ¬ ExitFile.drained outer.mem (ExitFile.fp outer)
  entered : Thread.enterFn image (WriterCase.name first) inner.args inner.mem callbackFrames = some t
  memory : OutputMemory parent inner.mem
  area : StreamArea c.rsp inner.mem
  stack : inner.rsp = c.rsp-48

theorem outputCall {c parent outer t} (start : StaticStart c parent) (h : OutputEntry c parent outer)
    (at_ : Thread.enterFn image "close_file" outer.args outer.mem outputFrames = some t)
    (dirty : ¬ ExitFile.drained outer.mem (ExitFile.fp outer)) :
    ∃ inner first v u, OutputCall c parent outer inner first v u ∧ Span 14 t u := by
  obtain ⟨first,installed⟩ : ∃ first, field outer.mem (ExitFile.fp outer) 72 64 = link (WriterCase.name first) := by
    rcases h.file.callbacks.2.2.2 with a | b
    · exact ⟨true,a⟩
    · exact ⟨false,b⟩
  obtain ⟨_,w,at1,front,regs⟩ := ExitFile.enter h.room outputFrames
  cases Option.some.inj (at_.symm.trans at1)
  have geo := ExitFile.pushFrame outer
  have file := WriteRequest.fileAccessOfSpace h.room.access geo.space
  have wr := geo.writable (show Writable code outer.mem (ExitFile.childSlot outer) 8 from h.stack.write 2 (by decide))
  obtain ⟨v,test,live⟩ := ExitFile.writeTest (m:=ExitFile.pushed outer) regs file outputFrames
  have dirty' : ¬ ExitFile.drained (ExitFile.pushed outer) (ExitFile.fp outer) := by
    unfold ExitFile.drained
    rw [h.room.pushedField 40 64 (by decide) (by decide),h.room.pushedField 56 64 (by decide) (by decide)]
    exact dirty
  rw [ite_eq_right dirty'] at test
  have target := (h.room.pushedField 72 64 (by decide) (by decide)).trans installed
  obtain ⟨inner,writer,call⟩ := ExitFile.writerDispatch live file first target wr outputFrames
  obtain ⟨u,entered⟩ : ∃ u, Thread.enterFn image (WriterCase.name first) inner.args inner.mem callbackFrames = some u := by
    cases first
    · exact ⟨_,by rw [WriterCase.name,ite_eq_right (by decide),Thread.enterFn_of_func WriteRequest.lookup]; rfl⟩
    · exact ⟨_,by rw [WriterCase.name,ite_eq_left (by decide),Thread.enterFn_of_func StdoutWrite.lookup]; rfl⟩
  rw [entered] at call
  have path := (front.trans (StepsLe.blockAt ExitFile.lookup test (by decide : max 1 (Fn.close_file.counts 2).length ≤ 3))).trans
    (StepsLe.blockAt ExitFile.lookup call (by decide : max 1 (Fn.close_file.counts 3).length ≤ 4))
  have slot : ExitFile.childSlot outer = c.rsp-48 := by unfold ExitFile.childSlot; rw [h.sp,BitVec.sub_sub]; rfl
  have frame : KeptBytes (ExitFile.pushed outer) inner.mem [(c.rsp-48,8)] := by
    rw [writer.memory,←slot]; exact KeptBytes.store _ _ _
  have deep := deepWord (rsp:=c.rsp) (k:=48) (by decide) (by decide)
  obtain ⟨mem,area⟩ := h.pushed start
  exact ⟨inner,first,v,u,⟨h,live,writer,dirty,entered,mem.slots start area frame deep,area.slots frame deep,
    writer.stack.trans slot⟩,toWriter at_ entered path⟩

def AtWriter (l : Launch) (used : Nat) (c : ExitCall) (parent : Call) (suffix : Nat) : Prop :=
  ∀ {outer inner first v t w m}, Musl.Stdio.Exit.Live parent w → OutputMemory parent m →
    Musl.Stdio.Exit.Child parent .output w m Musl.Stdio.stdout outer → OutputCall c parent outer inner first v t →
    ∀ {x : State image}, Agrees instrs.lifting x → Running x l.tid (t.withStore x.machine.external) →
      TravelReady l x.machine → StreamKernel l used x.machine →
      x.machine.external.currentSpace? = inner.mem.currentSpace? → x.machine.external.backing = inner.mem.backing →
      ExitPath l x.machine (suffix+armedCount x.machine.external)

/-- A drained stdout proceeds directly to the last static FILE and exit_group.
    Otherwise the continuation starts at the physically installed callback. -/
theorem outputBranches {l used c parent suffix} (start : StaticStart c parent) (zero : c.code=0)
    (next : AtWriter l used c parent suffix) : AtStdout l used c parent (49+suffix) := by
  intro x w ag run ready kernel live mem area
  obtain ⟨outer,t,child,opened,entered,dispatch⟩ := openOutput start live mem area
  by_cases empty : ExitFile.drained outer.mem (ExitFile.fp outer)
  · obtain ⟨v,reg,span⟩ := outputDrained start live mem child opened empty entered
    obtain ⟨post,area'⟩ := opened.pushed start
    refine ((dispatch.trans span).stream (suffix:=30) ?_ ag run ready kernel).weaken (by omega)
    intro y agrees running travel pipe hs hb
    have here := post.memory hs hb
    exact finishStderr start zero agrees running travel pipe reg here.view (here.file (.inr rfl) start.stderr)
      (area'.memory hs hb)
  · obtain ⟨inner,first,v,u,packet,span⟩ := outputCall start opened entered empty
    refine ((dispatch.trans span).stream (suffix:=suffix) ?_ ag run ready kernel).weaken (by omega)
    intro y agrees running travel pipe hs hb
    have st := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr packet.entered)
    rw [st] at hs hb
    exact next live mem child packet agrees running travel pipe hs hb

end ProvableZdr.Llama2c.Main.Exit
