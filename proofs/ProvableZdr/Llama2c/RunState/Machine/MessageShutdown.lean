import ProvableZdr.Llama2c.RunState.Machine.MessageRaw
import ProvableZdr.Llama2c.RunState.Machine.WriterShutdown
import ProvableZdr.Llama2c.RunState.Machine.MessageSpan

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.CallLegs Llama2c.Main Llama2c.Main.Exit Musl.Stdio Llama2c.Calls Mallocng

theorem messageShutdownGame {l s J c m v args above} {x : LinuxUserProofs.VM.State image} {u frames}
    (input : MessageInput l s J c) (frame : MessageStore c m)
    (window : Window m (word v 4) 2216 above) (floor : 0x419000≤(word v 4).toNat-2216)
    (sp : word args 4=word v 4-8) (fs : word args 53=0x418078) (status : word args 7=1)
    (history : TimersExpired (Diagnostic.pushed v m 0x4017b9) x.machine.external)
    (entered : Thread.enterFn image "exit" args x.machine.external frames=some u)
    (timers : ReachableTimersQuiet x.machine l.tid)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid u) (travel : TravelReady l x.machine) (pipes : PipeFrame l x.machine) :
    TerminalGame l x (163+armedCount x.machine.external) := by
  let caller : Call := ⟨args,x.machine.external⟩
  have push := window.writeAt (k:=8) (n:=8) (by decide) (by decide)
  have height : (word v 4-8).toNat=(word v 4).toNat-8 := window.at_ (k:=8) (by decide)
  have address : 0x419000≤(word v 4-8).toNat := by
    rw [height]; exact Nat.le_trans floor (Nat.sub_le_sub_left (by decide) _)
  have kept := frame.afterLink _ (0x4017b9 : BitVec 64) address push window.injective
  have physical := kept.afterTimers history
  have words := physical.shutdown input
  have edit := KeptBytes.store m (word v 4-8) (0x4017b9 : BitVec 64)
  have space := (congrArg (·.getD {}) history.memory.1).trans edit.space
  have room : Window caller.mem caller.rsp 2208 (above+8) := by
    change Window x.machine.external (word args 4) _ _
    rw [sp]; exact (window.lower (d:=8) (by decide)).of_space space
  have bottom : 0x419000≤caller.rsp.toNat-2208 := by
    change 0x419000≤(word args 4).toNat-2208
    rw [sp,height,Nat.sub_sub]; exact floor
  have process : MessageProcess l caller.mem := ⟨run.current,travel.exit,travel.owner,travel.absent,travel.files⟩
  obtain ⟨out,span,tag,slot⟩ := messageCleanupSpan input physical process rfl entered status fs room bottom
  have game := messageSpanGame (suffix:=10) span (fun _ => True) (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun ay running vr pp _ times => messageRawGame tag (Musl.Stdio.Exit.writableOfSpace (congrArg (·.getD {}) times.memory.1) slot) ay running vr pp)
    ag run travel pipes trivial
  -- The shared exit contract supplies the path. The instruction span also
  -- supplies the invariant for each decision prefix after the handoff.
  exact ⟨messageStatusAtPush input frame window floor sp fs status history entered timers ag run travel,game.held⟩

/-- The callback return and the caller's exit push lie on the same trace
    as the accepted writev, including expiries during the two epilogues. -/
theorem messageAfterReply {l s J c core writer before y} {reg : Regs} {mid : Musl.Stdio.Fwrite.Out}
    {answers raw kernel above} (input : MessageInput l s J c) (reached : MessageWriterAt c core writer)
    (fp : Fwrite.fp c=stderr) (src : Fwrite.src c=0x413000) (len : Fwrite.total c=15)
    (saved : PipeWrite.FwriteFrame c core writer) (scratch : WriteRequest.Scratch writer)
    (quiet : Free.ReturnTimers writer.mem l.tid)
    (window : Window c.mem (c.rsp+8) 2216 above) (floor : 0x419000≤(c.rsp+8).toNat-2216)
    (ret : CallReturns instrs.lifting before answers l.tid "__stdio_write" 12 (Fwrite.frames messageFwriteFrames)
      (Fn.__stdio_write.b12 place___stdio_write) kernel reg y)
    (callback : PipeWrite.Post writer 2 l.ports.sink l.tid before.machine raw kernel y.machine.external reg mid)
    (path : ExecWithin image 39 (WriteRequest.block 12 Fn.__stdio_write.b12 reg y.machine.external []) mid)
    (ready : TravelReady l y.machine) (pipes : PipeFrame l y.machine) :
    TerminalGame l y (222+armedCount y.machine.external) := by
  obtain ⟨out,abi,store,count,through⟩ := PipeWrite.fwriteReturn saved scratch callback path
  have pop : Thread.ret image messageFwriteFrames out=.next (block 23 (Fn.malloc_run_state.b23 π) out.values out.store messageParent) := by
    have tag := abi.1.trans (congrArg (fun pc : BitVec 64 => some (⟨64,pc⟩ : Value)) input.ret)
    change Thread.ret image (Diagnostic.frames 23 0x4017af messageParent) out = _
    rw [Diagnostic.frames,Thread.ret_call,tag,ite_eq_left (by simp [Frame.accepts]),Thread.enter_of_func lookup];rfl
  have elapsed : TimersExpired mid.store out.store := store ▸ .refl _
  have silent : ReachableTimersQuiet {before.machine with external:=out.store} l.tid :=
    store ▸ callback.reachable (quiet _ (.refl _))
  have post : MessageReturned instrs.lifting c writer l.tid l.ports.sink messageParent before.machine answers out :=
    ⟨abi,reached.vector,⟨before,y,raw,kernel,reg,mid,rfl,ret,callback,count,elapsed⟩,silent⟩
  have file := messageReturnMemory input reached fp src len post
  have room : Window out.store (word out.values 4) 2216 above := abi.2.1 ▸ window.of_space file.space
  have low : 0x419000≤(word out.values 4).toNat-2216 := abi.2.1 ▸ floor
  have fs : word out.values 53=0x418078 := (congrArg Prod.fst abi.2.2.2.2.2.2.2.2).trans input.tls
  obtain ⟨args,edge,status,sp,controls⟩ := Diagnostic.exitOne out.values out.store messageParent
    (room.writeAt (k:=8) (n:=8) (by decide) (by decide))
  let pushed := Diagnostic.pushed out.values out.store 0x4017b9
  let frames := Diagnostic.frames 24 0x4017b9 messageParent
  obtain ⟨t,enter⟩ : ∃ t, Thread.enterFn image "exit" args pushed frames=some t := by
    rw [Thread.enterFn_of_func Exit.func_exit];exact ⟨_,rfl⟩
  change (block 23 _ out.values out.store messageParent).blockStep image=.ofOption (Thread.enterFn image "exit" args pushed frames) at edge
  rw [enter] at edge
  have call := (MessageExitSites.callExit.checked lookup (by rfl)).edge lookup (by decide) edge
  have all := (messageReturnSpan (through messageFwriteFrames _ pop)).trans call
  apply messageSpanGame (suffix:=163) all (fun _ => True) (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) _ ret.agrees ret.running ready pipes trivial
  intro z az rz vr pp _ times
  rw [Thread.enterFn_store enter] at times
  have actual : Thread.enterFn image "exit" args z.machine.external frames=some (t.withStore z.machine.external) := by
    obtain ⟨F,body,fn,b,rfl⟩ := Thread.enterFn_eq_some enter
    rw [Thread.enterFn_of_func fn];exact Thread.enter_of_blocks fn b _ _ _
  have atPush : ReachableTimersQuiet {z.machine with external:=pushed} l.tid := by
    obtain ⟨_,eq⟩ := (KeptBytes.store out.store (word out.values 4-8) (0x4017b9 : BitVec 64)).eq
    change ReachableTimersQuiet {z.machine with external:=memStore out.store (word out.values 4-8) (0x4017b9 : BitVec 64)} l.tid
    rw [eq];exact silent
  have timed := Musl.Stdio.expiredReachableTimers (s:={z.machine with external:=pushed}) times atPush
  exact messageShutdownGame input file room low sp
    ((congrArg (Value.get 64) (controls (⟨53,by decide⟩) (by decide))).trans fs) status times actual timed az rz vr pp

end ProvableZdr.Llama2c.RunState.Machine
