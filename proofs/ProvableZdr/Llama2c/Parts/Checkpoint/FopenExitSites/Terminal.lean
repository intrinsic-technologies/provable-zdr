import ProvableZdr.Llama2c.Parts.Checkpoint.FopenExitSites.ReturnMemory
import ProvableZdr.Llama2c.Parts.Checkpoint.RawExitSites.Return
import ProvableZdr.Llama2c.Parts.Checkpoint.RawExitSites.Exit
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFormatterReturn
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFormatStart
import ProvableZdr.Llama2c.RunState.Machine.DiagnosticPending
import ProvableZdr.Llama2c.RunState.Machine.MessageFunding

namespace ProvableZdr.Llama2c.Parts.Checkpoint.FopenExitSites

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Spec.Llama2c Composition Concrete CallLegs Musl.Stdio Llama2c.Calls
open Basic Llama2c.ReadCheckpoint Llama2c.Main.Exit ProvableZdr.Llama2c.RunState.Machine WriteRequest

set_option maxRecDepth 18000

private theorem afterReply {l : Launch} {v : Regs} {s : KernelState} {h} (p : @CheckpointWritePacket v s.external h)
    (saved : CheckpointSaved p) (ad : CheckpointWriteAdmission p l)
    (common : DiagnosticCommon v s.external) (table : ExitFileTable [] s.external)
    (reads : ExitReads s.external) (tidWord : memLoad s.external 0x4180a8 32 = BitVec.ofNat 32 l.tid.val)
    {before y : LinuxUserProofs.VM.State image} {answers raw k regs o}
    (ret : CallReturns instrs.lifting before answers l.tid "__stdio_write" 12 checkpointWriteStack
      (Fn.__stdio_write.b12 place___stdio_write) k regs y)
    (post : PipeWrite.Post p.writer 2 l.ports.sink l.tid before.machine raw k y.machine.external regs o)
    (path : ExecWithin image 39 (WriteRequest.block 12 Fn.__stdio_write.b12 regs y.machine.external []) o)
    (travel : TravelReady l y.machine) (pipes : PipeFrame l y.machine) :
    TerminalGame l y (237+armedCount y.machine.external) := by
  obtain ⟨⟨file,old,foot⟩,rd,wordRet,store⟩ := formatterReturnMemory p saved ad post
  obtain ⟨result,out,_,s1,abi,s2,_,span⟩ := checkpointFormatterReturn [] h.entry h.arrived h.pc
    p.flush p.room.call.push post path file old foot rd wordRet
  have fs : word out.values 53 = 0x418078 := (congrArg Prod.fst abi.2.2.2.2.2.2.2.2).trans
    ((congrArg (Value.get 64) (h.callerArgs.2.2.2.2.2.get 53 (by decide) (by decide))).trans common.fs)
  have stack : word out.values 4 - 8 = slot v := by
    have sp : h.caller.rsp = slot v := h.callerArgs.2.2.2.2.1
    rw [abi.2.1]; change h.caller.rsp + 8 - 8 = _; rw [sp]; bv_omega
  apply messageSpanGame (suffix:=165) span (fun _ => True)
    (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) _ ret.agrees ret.running travel pipes trivial
  intro z az run ready pp _ times
  change TimersExpired out.store z.machine.external at times
  rw [s2,s1] at times
  have now := store.afterTimers times
  have read {a n} (r : Readable s.external a n) := Musl.Stdio.Exit.readableOfSpace now.space r
  have words : ExitReads z.machine.external :=
    ⟨⟨read reads.fini.1,(now.load _ _ (by decide) (.inl (by decide)) (.inl (by decide))).trans reads.fini.2⟩,
     ⟨read reads.weak.1,(now.load _ _ (by decide) (.inl (by decide)) (.inl (by decide))).trans reads.weak.2⟩,
     ⟨read reads.lock.1,(now.load _ _ (by decide) (.inr (by decide)) (.inl (by decide))).trans reads.lock.2⟩,
     read reads.tid,read reads.flag⟩
  have tid := (now.load 0x4180a8 32 (by decide) (.inr (by decide)) (.inl (by decide))).trans tidWord
  obtain ⟨above,window,top⟩ := common.window
  have geometry : DiagnosticCommon out.values z.machine.external :=
    ⟨⟨above,stack ▸ window.of_space now.space,top⟩,stack ▸ Musl.Stdio.Exit.writableOfSpace now.space common.push,
     stack ▸ common.floor,fs,read common.tls.1,
     (now.load _ _ (by decide) (.inr (by decide)) (.inl (by decide))).trans common.tls.2⟩
  exact RawExitSites.exitWithLocalWords .failedFopen words tid geometry
    (RawExitSites.checkpointReturnedTable now table) (by simp) az run ready pp

theorem terminal {l : Launch} {v : Regs} {k : KernelData} {x : LinuxUserProofs.VM.State image} (device : PipeDevice l)
    (entry : DiagnosticEntry l 25 (Fn.read_checkpoint.b25 place_read_checkpoint) v x.machine)
    (reads : ExitReads x.machine.external) (tidWord : memLoad x.machine.external 0x4180a8 32 = BitVec.ofNat 32 l.tid.val)
    (empty : (pipeBytes x.machine l.ports.sink).length = 0)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (ReadCheckpoint.block 25 (Fn.read_checkpoint.b25 place_read_checkpoint) v k []))
    (only : OnlyTask x.machine l.tid) (safe : Safe l.initial x.machine l.tid l.ports)
    (pipes : PipeFrame l x.machine) (kf : KernelFacts l x.machine) :
    TerminalGame l x (17197+armedCount x.machine.external) := by
  have hk : k = x.machine.external := by
    obtain ⟨task, hit, phase⟩ := run.user
    exact ((ag.tasks l.tid _ run.position).user hit phase).2.2.2.2.2
  subst hk
  obtain ⟨h⟩ := checkpointOutputStart entry
  obtain ⟨p⟩ := checkpointWritePacket h
  cases entry with
  | b25 common data _ _ _ _ _ =>
    have saved := checkpointSaved p common
    have ad := checkpointWriteAdmission p saved common data pipes run.current kf
    obtain ⟨sp,source⟩ := ad.source
    let funds := MessageFunds l
    apply messageSpanGame (suffix:=239) p.path funds MessageFunds.native (fun tm => MessageFunds.expired tm)
      _ ag run (travelReadyOfKernel safe only kf) pipes ⟨kf.toKernelStore,empty⟩
    intro y ay running travel pp paid elapsed
    apply messageCallGame (u:=WriteRequest.block 11 Fn.__stdio_write.b11 p.beforeCall (prepared p.writer) checkpointWriteStack)
      (suffix:=238) WriteRequest.syscallSite (writerInstruction p.syscall) (fun _ => writerPC _ _ _)
      funds (fun tm => MessageFunds.expired tm) _ _ ay running travel pp paid elapsed (Nat.le_refl _)
    intro z captured prior az ready pipe original before phase pend number live
    have now := original.phase phase (phase.current.symm.trans pend.current)
    have view := phase.memory (phase.current.symm.trans pend.current)
    have load := Musl.memLoad_of_memory (view.1.trans before.memory.1) (view.2.trans before.memory.2.1)
    have clear : stdoutPending z.machine = 0 := by
      unfold stdoutPending filePending
      rw [load (0x417220+40) 64,load (0x417220+56) 64]
      change (field (prepared p.writer) Musl.Stdio.stdout 40 64).toNat - (field (prepared p.writer) Musl.Stdio.stdout 56 64).toNat = 0
      rw [ad.stdout,Nat.sub_self]
    apply diagnosticPendingGame (suffix:=237) device p.input source ad.scratch ad.environment ad.lowRet
      (p.req.capture number live) (p:=Vfprintf.scratchBuffer h.vf) (len:=22) (trailing:=true) p.vector.2.2
      (by decide) (fun ret post path vr pp => afterReply p saved ad common data.table reads tidWord ret post path vr pp)
      _ az ready pipe now.kernel _ pend before phase (Nat.le_refl _)
    rw [clear,now.sink]; decide

end ProvableZdr.Llama2c.Parts.Checkpoint.FopenExitSites
