import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFormatStart
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFormatReply

namespace ProvableZdr.Llama2c.ReadCheckpoint

open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs Llama2c.Main.Exit ProvableZdr.Llama2c.RunState.Machine
set_option maxRecDepth 12000

/-- At b25 the native formatter prepares the 22-byte writev to stderr.
    Both pipe replies restore the FILE and the caller's saved words. -/
theorem checkpointFormatWrite {l : Launch} {v s}
    (entry : DiagnosticEntry l 25 (Fn.read_checkpoint.b25 place_read_checkpoint) v s)
    (pipes : PipeFrame l s) (current : s.external.current=some l.tid) (kf : KernelFacts l s) :
    Nonempty (CheckpointFormatWrite l v s.external 16958) := by
  obtain ⟨h⟩ := checkpointOutputStart entry
  obtain ⟨p⟩ := checkpointWritePacket h
  cases entry with
  | b25 common data _ _ _ _ _ =>
    have saved := checkpointSaved p common
    have ad := checkpointWriteAdmission p saved common data pipes current kf
    exact ⟨⟨h.caller,h.vf,p.mid,p.writer,p.beforeCall,p.args,h.callerArgs,h.callerMem,h.pc,h.entry,h.arrived,
      p.flush,p.room.call.push,p.path,p.syscall,p.req,ad.source,p.input,ad.scratch,ad.environment,ad.lowRet,
      p.vector.2.2,ad.stdout,fun post => checkpointFormatReturnRoom p saved ad common data post⟩⟩

/-- Unconditional failed-fopen exit, including timer expiries and either
    accepted writev reply. The ordinary instruction budget is 17,197. -/
theorem checkpointFopenExit {l : Launch} (words : ShutdownWords l) (device : PipeDevice l)
    {v k ds x base} (fit : 17197≤base)
    (entry : DiagnosticEntry l 25 (Fn.read_checkpoint.b25 place_read_checkpoint) v x.machine)
    (ex : (Ladder.trace P l.initial ds).ending=.exhausted) (atX : atPrefix l ds=x.machine)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (ReadCheckpoint.block 25 (Fn.read_checkpoint.b25 place_read_checkpoint) v k []))
    (only : OnlyTask x.machine l.tid) (phys : Safe l.initial x.machine l.tid l.ports ∧ PipeFrame l x.machine)
    (kf : KernelFacts l x.machine) : CheckpointDiagnosticFinish l (base+armedCount l.initial.external) ds x := by
  obtain ⟨native⟩ := checkpointFormatWrite entry phys.2 run.current kf
  exact checkpointFopenFramed words device fit entry native ex atX ag run only phys kf

/-- Dispatch all four checkpoint-reader diagnostic landings from their
    physical entry evidence. -/
theorem checkpointDiagnosticExit {l : Launch} (words : ShutdownWords l) (device : PipeDevice l)
    {b body v k ds x base} (fits : 17197≤base) (entry : DiagnosticEntry l b body v x.machine)
    (ex : (Ladder.trace P l.initial ds).ending=.exhausted) (atX : atPrefix l ds=x.machine)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (ReadCheckpoint.block b body v k []))
    (only : OnlyTask x.machine l.tid) (phys : Safe l.initial x.machine l.tid l.ports ∧ PipeFrame l x.machine)
    (kf : KernelFacts l x.machine) : CheckpointDiagnosticFinish l (base+armedCount l.initial.external) ds x := by
  cases entry with
  | b24 fp common table sep =>
    exact checkpointShortFramed words device (by omega) (.b24 fp common table sep) ex atX ag run only phys kf
  | b25 common data align ro above rd path =>
    exact checkpointFopenExit words device fits (.b25 common data align ro above rd path) ex atX ag run only phys kf
  | b27 common data literal =>
    exact checkpointLiteralFramed .mmap words device (by omega) (.b27 common data literal) ex atX ag run only phys kf
  | b29 common data literal =>
    exact checkpointLiteralFramed .reopen words device (by omega) (.b29 common data literal) ex atX ag run only phys kf

end ProvableZdr.Llama2c.ReadCheckpoint
