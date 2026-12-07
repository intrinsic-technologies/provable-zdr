import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointDiagnosticArms
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFormatterReturn

namespace ProvableZdr.Llama2c.ReadCheckpoint

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs Musl.Stdio Llama2c.Calls Llama2c.Main.Exit ProvableZdr.Llama2c.RunState.Machine
open WriteRequest

set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

/-- Physical memory needed after the actual temporary FILE flush. The caller
    window and saved Img.link are at the fprintf entry RSP. -/
structure CheckpointFormatReturnRoom (p vf : Call) (m : KernelData) : Prop where
  file : FileAccess m (Vfprintf.stream vf)
  oldBuffer : Readable m (Vfprintf.oldBuffer vf) 8
  footer : Vfprintf.OutputFooter vf (Vfprintf.unbuffer vf m)
  space : Memory.space (Vfprintf.restored vf (Vfprintf.unbuffer vf m)) = Memory.space p.mem
  saved : memLoad (Vfprintf.restored vf (Vfprintf.unbuffer vf m)) p.rsp 64 = p.ret
  self : memLoad (Vfprintf.restored vf (Vfprintf.unbuffer vf m)) 0x418078 64 = 0x418078
  table : ExitFileTable [] (Vfprintf.restored vf (Vfprintf.unbuffer vf m))

/-- Native evidence for the formatted output pass. The bridge handles all
    VM decisions, including timer expiries and both outcomes of the writev. -/
structure CheckpointFormatWrite (l : Launch) (v : Regs) (m : KernelData) (front : Nat) where
  caller : Call
  vf : Call
  mid : Output Value KernelData Reg.count
  writer : Call
  beforeCall : Regs
  args : Regs
  callerArgs : FprintfArgs v m caller.args
  callerMem : caller.mem = memStore m (slot v) (0x402122 : Ptr)
  returnPC : caller.ret = 0x402122
  printEntry : Print.Entry caller
  arrived : Print.Arrived caller true vf
  flush : Vfprintf.FlushAt vf mid writer
  push : Writable code mid.store (Vfprintf.coreSlot vf) 8
  path : Span front (ReadCheckpoint.block 25 (Fn.read_checkpoint.b25 place_read_checkpoint) v m [])
    (WriteRequest.block 11 Fn.__stdio_write.b11 beforeCall (prepared writer)
      (Vfprintf.writeFrames (Print.frames true (frames 26 0x402122 []))))
  syscall : (WriteRequest.block 11 Fn.__stdio_write.b11 beforeCall (prepared writer)
      (Vfprintf.writeFrames (Print.frames true (frames 26 0x402122 [])))).blockStep image =
    .kernel args (prepared writer) (.block "__stdio_write" 11 12 (Vfprintf.writeFrames (Print.frames true (frames 26 0x402122 []))))
  req : Request writer 2 (iovAddr writer) (iovCount writer) (buffered writer + count writer) args
  source : ∃ sp, Source writer sp
  input : Input writer 2
  scratch : Scratch writer
  environment : PipeWrite.Environment writer 2 l.ports.sink
  lowRet : writer.ret.toNat < Memory.userLimit
  vector : entries writer = diagnosticBuffers (Vfprintf.scratchBuffer vf) 22 true
  stdout : field (prepared writer) Musl.Stdio.stdout 40 64 = field (prepared writer) Musl.Stdio.stdout 56 64
  returnRoom : ∀ {before raw k m' regs o}, PipeWrite.Post writer 2 l.ports.sink l.tid before raw k m' regs o →
    CheckpointFormatReturnRoom caller vf o.store

private theorem CheckpointFormatWrite.afterReply {l v m n} (f : CheckpointFormatWrite l v m n)
    (words : ShutdownWords l) (common : DiagnosticCommon v m)
    {before y : LinuxUserProofs.VM.State image} {answers raw k regs o}
    (ret : CallReturns instrs.lifting before answers l.tid "__stdio_write" 12
      (Vfprintf.writeFrames (Print.frames true (frames 26 0x402122 []))) (Fn.__stdio_write.b12 place___stdio_write) k regs y)
    (post : PipeWrite.Post f.writer 2 l.ports.sink l.tid before.machine raw k y.machine.external regs o)
    (path : ExecWithin image 39 (WriteRequest.block 12 Fn.__stdio_write.b12 regs y.machine.external []) o)
    (vr : TravelReady l y.machine) (pipe : PipeFrame l y.machine) (reached : Reached l y.machine) :
    TerminalGame l y (237+armedCount y.machine.external) := by
  have mem := f.returnRoom post
  have pushed : KeptBytes m f.caller.mem [(slot v,8)] := f.callerMem ▸ KeptBytes.store ..
  have rsp : f.caller.rsp = slot v := f.callerArgs.2.2.2.2.1
  have rd : Readable f.caller.mem f.caller.rsp 8 := by simpa [StackWords.slot] using f.printEntry.room.read 0
  obtain ⟨result,out,_,s1,abi,s2,_,span⟩ := checkpointFormatterReturn [] f.printEntry f.arrived f.returnPC
    f.flush f.push post path mem.file mem.oldBuffer mem.footer (Musl.Stdio.Exit.readableOfSpace mem.space rd) mem.saved
  have outMem := s2.trans s1
  have fs : word out.values 53 = 0x418078 := (congrArg Prod.fst abi.2.2.2.2.2.2.2.2).trans
    ((congrArg (Value.get 64) (f.callerArgs.2.2.2.2.2.get 53 (by decide) (by decide))).trans common.fs)
  have stack : word out.values 4 - 8 = slot v := by rw [abi.2.1]; change f.caller.rsp + 8 - 8 = _; rw [rsp]; bv_omega
  apply messageSpanGameAlong (Reached l) (fun h go => h.step go) (suffix:=165) span (fun _ => True)
    (fun _ _ => trivial) (fun _ _ _ _ _ => trivial) _ ret.agrees ret.running vr pipe trivial reached
  intro z az run ready pp _ times hz
  change TimersExpired out.store z.machine.external at times
  rw [outMem] at times
  have view := (congrArg (·.getD {}) times.memory.1).trans (mem.space.trans pushed.space)
  obtain ⟨above,window,top⟩ := common.window
  have geometry : DiagnosticCommon out.values z.machine.external :=
    ⟨⟨above, stack ▸ window.of_space view, top⟩, stack ▸ Musl.Stdio.Exit.writableOfSpace view common.push,
      stack ▸ common.floor, fs, Musl.Stdio.Exit.readableOfSpace view common.tls.1,
      (Musl.memLoad_of_memory times.memory.1 times.memory.2.1 _ _).trans mem.self⟩
  exact checkpointExitOfTravel .failedFopen words hz geometry (exitFileTableAfterTimers mem.table times) (by simp) az run ready pp

/-- The formatted diagnostic charges its 22-byte writev and returns through
    b26 into exit(1). The ordinary bound is the native prefix plus 239. -/
theorem checkpointFopenFramed {l : Launch} (words : ShutdownWords l) (device : PipeDevice l)
    {v k ds x base front} (fit : front+239 ≤ base)
    (entry : DiagnosticEntry l 25 (Fn.read_checkpoint.b25 place_read_checkpoint) v x.machine)
    (native : CheckpointFormatWrite l v x.machine.external front)
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted) (atX : atPrefix l ds = x.machine)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (ReadCheckpoint.block 25 (Fn.read_checkpoint.b25 place_read_checkpoint) v k []))
    (only : OnlyTask x.machine l.tid) (phys : Safe l.initial x.machine l.tid l.ports ∧ PipeFrame l x.machine)
    (kf : KernelFacts l x.machine) : CheckpointDiagnosticFinish l (base+armedCount l.initial.external) ds x := by
  have hk : k = x.machine.external := by
    obtain ⟨task,found,phase⟩ := run.user
    exact ((ag.tasks l.tid _ run.position).user found phase).2.2.2.2.2
  subst hk
  cases entry with
  | b25 common data _ _ _ _ _ =>
    apply terminalGameToFramedToCut device _ atX kf.armedBound fit
    let funds := fun s => MessageFunds l s (fun used => used + 22 ≤ Llama2c.outMax)
    apply messageSpanGameAlong (Reached l) (fun h go => h.step go) (suffix:=239) native.path
      funds MessageFunds.native (fun tm => MessageFunds.expired tm) _ ag run (travelReadyOfKernel phys.1 only kf)
      phys.2 ⟨kf.toKernelStore,data.sinkBudget⟩ ⟨ds,ex,atX⟩
    intro y ay running travel pp paid elapsed hy
    apply messageCallGameAlong (Reached l) (fun h go => h.step go)
      (u:=WriteRequest.block 11 Fn.__stdio_write.b11 native.beforeCall (prepared native.writer)
        (Vfprintf.writeFrames (Print.frames true (frames 26 0x402122 []))))
      (suffix:=238) WriteRequest.syscallSite (writerInstruction native.syscall) (fun _ => writerPC _ _ _)
      funds (fun tm => MessageFunds.expired tm) _ _ ay running travel pp paid elapsed hy (Nat.le_refl _)
    intro z captured prior az ready pipe original before phase pend number live hz
    have now := original.phase phase (phase.current.symm.trans pend.current)
    have view := phase.memory (phase.current.symm.trans pend.current)
    have load := Musl.memLoad_of_memory (view.1.trans before.memory.1) (view.2.trans before.memory.2.1)
    have clear : stdoutPending z.machine = 0 := by
      unfold stdoutPending filePending
      rw [load _ 64, load (0x417220+56) 64]
      change (field (prepared native.writer) Musl.Stdio.stdout 40 64).toNat - (field (prepared native.writer) Musl.Stdio.stdout 56 64).toNat = 0
      rw [native.stdout,Nat.sub_self]
    obtain ⟨sp,source⟩ := native.source
    apply diagnosticPendingGameAlong (Reached l) (fun h go => h.step go) (suffix:=237)
      device native.input source native.scratch native.environment native.lowRet (native.req.capture number live)
      native.vector (by decide) (fun ret post path vr pipe reached => native.afterReply words common ret post path vr pipe reached)
      _ az ready pipe now.kernel _ pend before phase hz (Nat.le_refl _)
    rw [clear,Nat.add_zero]; exact now.sink

/-- Dispatch the four reader branches with the local physical evidence from
    their landing. Only the fopen failure requires the formatted writer. -/
theorem checkpointDiagnosticFramed {l : Launch} (words : ShutdownWords l) (device : PipeDevice l)
    {b body v k ds x base} (fits : 336 ≤ base)
    (entry : DiagnosticEntry l b body v x.machine)
    (formatted : b = 25 → ∃ n, n+239 ≤ base ∧ Nonempty (CheckpointFormatWrite l v x.machine.external n))
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted) (atX : atPrefix l ds = x.machine)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (ReadCheckpoint.block b body v k []))
    (only : OnlyTask x.machine l.tid) (phys : Safe l.initial x.machine l.tid l.ports ∧ PipeFrame l x.machine)
    (kf : KernelFacts l x.machine) : CheckpointDiagnosticFinish l (base+armedCount l.initial.external) ds x := by
  cases entry with
  | b24 fp common table sep =>
    exact checkpointShortFramed words device (by omega) (.b24 fp common table sep) ex atX ag run only phys kf
  | b25 common data align ro above rd path =>
    obtain ⟨_,fit,⟨native⟩⟩ := formatted rfl
    exact checkpointFopenFramed words device fit (.b25 common data align ro above rd path) native ex atX ag run only phys kf
  | b27 common data literal =>
    exact checkpointLiteralFramed .mmap words device fits (.b27 common data literal) ex atX ag run only phys kf
  | b29 common data literal =>
    exact checkpointLiteralFramed .reopen words device fits (.b29 common data literal) ex atX ag run only phys kf

end ProvableZdr.Llama2c.ReadCheckpoint
