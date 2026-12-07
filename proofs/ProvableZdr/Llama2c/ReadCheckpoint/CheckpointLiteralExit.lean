import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLiteralReturn
import ProvableZdr.Llama2c.RunState.Machine.DiagnosticPending

namespace ProvableZdr.Llama2c.ReadCheckpoint

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs Musl.Stdio Llama2c.Calls
open Llama2c.Main.Exit ProvableZdr.Llama2c.RunState.Machine WriteRequest

set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

private theorem literalAfterReply {l : Launch} {v s b body msg pc c core writer}
    (site : CheckpointLiteral b body msg pc) (words : ShutdownWords l) (common : DiagnosticCommon v s.external)
    (data : DiagnosticMessage l v s 13) (args : FwriteArgs msg v s.external c.args)
    (mem : c.mem = memStore s.external (slot v) pc) (returnPC : c.ret = pc)
    (atWriter : LiteralWriterAt msg 13 c core writer) (ad : LiteralAdmission l c core writer)
    {before y : LinuxUserProofs.VM.State image} {answers raw kernel regs o}
    (ret : CallReturns instrs.lifting before answers l.tid "__stdio_write" 12 (Fwrite.frames (frames (b+1) pc []))
      (Fn.__stdio_write.b12 place___stdio_write) kernel regs y)
    (post : PipeWrite.Post writer 2 l.ports.sink l.tid before.machine raw kernel y.machine.external regs o)
    (path : ExecWithin image 39 (WriteRequest.block 12 Fn.__stdio_write.b12 regs y.machine.external []) o)
    (ready : TravelReady l y.machine) (pipes : PipeFrame l y.machine) (reached : Reached l y.machine) :
    TerminalGame l y (222+armedCount y.machine.external) := by
  have sp : c.rsp = slot v := args.2.2.2.2.1
  have push : KeptBytes s.external c.mem [(slot v,8)] := mem ▸ KeptBytes.store ..
  obtain ⟨above, window, top⟩ := common.window
  have wc : Window c.mem c.rsp 2208 above := sp ▸ window.of_space push.space
  have fileAt : Fwrite.fp c = stderr := args.2.2.2.1.trans data.stderrPtr.2
  have whereStack : 0x419000 ≤ (slot v).toNat := Nat.le_trans common.floor (Nat.sub_le _ _)
  have tab : ExitFileTable [] c.mem := by
    rw [mem]; exact exitFileTableAfterHighStore data.table window.injective whereStack common.push.1 (by simp)
  have fsC : word c.args 53 = 0x418078 :=
    (congrArg (Value.get 64) (args.2.2.2.2.2.get 53 (by decide) (by decide))).trans common.fs
  have self : memLoad c.mem 0x418078 64 = 0x418078 := by
    rw [mem]; exact (loadAfterHighStore window.injective (by decide) whereStack common.push.1).trans common.tls.2
  have memory := checkpointLiteralReturnStore atWriter ad wc top (sp ▸ common.floor) fileAt post
  obtain ⟨result, body', exitPC, abi, store, exit, through⟩ := site.returnSpan ad.saved ad.scratch post path returnPC
  have fs : word result.values 53 = 0x418078 := (congrArg Prod.fst abi.2.2.2.2.2.2.2.2).trans fsC
  have stack : word result.values 4 - 8 = c.rsp := by rw [abi.2.1]; bv_omega
  apply messageSpanGameAlong (Reached l) (fun h go => h.step go) (suffix:=165) through (fun _ => True)
    (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) _ ret.agrees ret.running ready pipes trivial reached
  intro z az run vr pp _ times hz
  change TimersExpired result.store z.machine.external at times
  rw [store] at times
  have now := memory.afterTimers times
  have geometry : DiagnosticCommon result.values z.machine.external := by
    refine ⟨⟨above,stack ▸ wc.of_space now.space,top⟩, ?_, stack ▸ (sp ▸ common.floor), fs, ?_⟩
    · rw [stack,sp]
      exact Musl.Stdio.Exit.writableOfSpace now.space (push.writable common.push)
    · exact ⟨Musl.Stdio.Exit.readableOfSpace now.space (push.readable common.tls.1),
        (now.load _ _ (by decide) (.inr (by decide)) (.inl (by decide))).trans self⟩
  exact checkpointExitOfTravel exit words hz geometry (checkpointReturnedTable now tab) (by simp) az run vr pp

/-- From b27 or b29, execute fwrite, charge the thirteen-byte writev on the
    sink, return through the same FILE frame, and terminate with exit_group(1). -/
theorem checkpointLiteralExit {l : Launch} {b body msg pc} (site : CheckpointLiteral b body msg pc)
    (words : ShutdownWords l) (device : PipeDevice l) {v k} {x : LinuxUserProofs.VM.State image}
    (reached : Reached l x.machine) (common : DiagnosticCommon v x.machine.external)
    (data : DiagnosticMessage l v x.machine 13) (literal : Readable x.machine.external msg 13)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (ReadCheckpoint.block b body v k []))
    (only : OnlyTask x.machine l.tid) (safe : Safe l.initial x.machine l.tid l.ports)
    (pipes : PipeFrame l x.machine) (kf : KernelFacts l x.machine) :
    TerminalGame l x (336+armedCount x.machine.external) := by
  have hk : k = x.machine.external := by
    obtain ⟨task, hit, phase⟩ := run.user
    exact ((ag.tasks l.tid _ run.position).user hit phase).2.2.2.2.2
  subst hk
  obtain ⟨c,core,writer,t,vv,regs,args,mem,ret,_,atWriter,span,sys,req⟩ := checkpointLiteralWritev site common data
  have ad := checkpointLiteralAdmission common data args mem ret (by cases site <;> decide)
    literal (by cases site <;> decide) atWriter pipes run.current kf
  obtain ⟨space,source⟩ := ad.source
  have fp : Fwrite.fp c = stderr := args.2.2.2.1.trans data.stderrPtr.2
  have sp : c.rsp = slot v := args.2.2.2.2.1
  have push : KeptBytes x.machine.external c.mem [(slot v,8)] := mem ▸ KeptBytes.store ..
  obtain ⟨above, window, top⟩ := common.window
  have wc : Window c.mem c.rsp 2208 above := sp ▸ window.of_space push.space
  have floor : 0x419000 ≤ c.rsp.toNat-2208 := sp ▸ common.floor
  have preparedLoad (a : Ptr) (small : a.toNat+8≤0x419000)
      (separate : NumDisjoint (a,8) (stderr,Musl.Stdio.fileBytes)) :
      memLoad (prepared writer) a 64 = memLoad x.machine.external a 64 := by
    apply (ad.window.loadOut (frame writer) (slotsIn writer rfl (by decide) (by decide) _)
      (show Outside writer.rsp 992 8 a 8 from ⟨Nat.le_trans small (by decide), .inl (Nat.le_trans small ad.floor)⟩)).trans
    apply (atWriter.loadOffFile wc top fp (a:=a) (n:=64) separate (Nat.le_trans small floor)).trans
    rw [mem]; exact loadAfterHighStore window.injective small (Nat.le_trans common.floor (Nat.sub_le _ _)) common.push.1
  let funds := fun s => MessageFunds l s (fun used => used + 13 ≤ Llama2c.outMax)
  have paid : funds x.machine := ⟨kf.toKernelStore, data.sinkBudget⟩
  apply messageSpanGameAlong (Reached l) (fun h go => h.step go) (suffix:=224) span
    funds MessageFunds.native (fun tm => MessageFunds.expired tm) _ ag run (travelReadyOfKernel safe only kf) pipes paid reached
  intro y ay running vr pp available elapsed hy
  apply messageCallGameAlong (Reached l) (fun h go => h.step go)
    (u:=WriteRequest.block 11 Fn.__stdio_write.b11 vv (prepared writer) (Fwrite.frames (frames (b+1) pc [])))
    (suffix:=223) WriteRequest.syscallSite (writerInstruction sys) (fun _ => writerPC _ _ _)
    funds (fun tm => MessageFunds.expired tm) _ _ ay running vr pp available elapsed hy (Nat.le_refl _)
  intro z captured prior az ready pipeZ original before changed pending number live hz
  have atCall := original.phase changed (changed.current.symm.trans pending.current)
  have view := changed.memory (changed.current.symm.trans pending.current)
  have load := Musl.memLoad_of_memory (view.1.trans before.memory.1) (view.2.trans before.memory.2.1)
  have stdoutEq : stdoutPending z.machine = stdoutPending x.machine := by
    unfold stdoutPending filePending
    rw [load (0x417220+40) 64,load (0x417220+56) 64,
      preparedLoad (0x417220+40) (by decide) (.inr (by decide)),preparedLoad (0x417220+56) (by decide) (.inr (by decide))]
  have zero := stdoutPending_of_drained (data.table.windows stdout (.inr (.inl rfl))).2.1
  have reserve : (pipeBytes z.machine l.ports.sink).length + stdoutPending z.machine + 13 ≤ Llama2c.outMax := by
    rw [stdoutEq,zero,Nat.add_zero]; exact atCall.sink
  exact diagnosticPendingGameAlong (Reached l) (fun h go => h.step go) (suffix:=222) device atWriter.input source
    ad.scratch ad.environment atWriter.lowRet (req.capture number live) (p:=msg) (len:=13) (trailing:=false)
    atWriter.vector (by decide) (fun retCall post path ready pipe reached =>
      literalAfterReply site words common data args mem ret atWriter ad retCall post path ready pipe reached)
    _ az ready pipeZ atCall.kernel reserve pending before changed hz (Nat.le_refl _)

end ProvableZdr.Llama2c.ReadCheckpoint
