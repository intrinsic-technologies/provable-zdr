import ProvableZdr.Gate.Proof.Sub.PreExec.ReporterEntry
import ProvableZdr.Gate.Proof.Sub.PreExec.IoPages
import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply

namespace ProvableZdr.Gate.Proof.Sub.PreExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack ChildExecPath KernelFrame
open ReporterStep

/-- The reporter can write its marker, block in pause, or exit. The transfer's page
origins preserve the child's private mappings even if the write delivers a signal. -/
theorem ReporterState.own_reply {h s w u tid p j n answers es r} (old : ReporterState s tid p)
    (inv : Invariant installed h s w) (src : SourceFacts h s) (other : tid ≠ pid1)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (gate : childExecutable s tid ≠ some 4) (held : Holds rules tid p (.reporter j) s)
    (next : Holds rules tid p (.reporter n) u) (step : Engine.step P s (.reply answers) = .next u es)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Outside u tid ∨ ReporterState u tid p := by
  rcases reporter_own_reply inv src other call gate held next (savedFrame_iff.mpr old.operands) step with out | frame
  · exact .inl out
  have finish (mem : SameMemory s.external r.kernel) (pages : PageStep s.external r.kernel) : ReporterState u tid p := by
    obtain ⟨⟨_,ready,noRestore⟩,_⟩ := handlerKept src.machine pending ran
    have after_ := completion ready noRestore done_
    have store := after_.stored (handler_unregistered src.machine call ran)
    have origins : TaskSpaceOrigins r.kernel u.external := by
      intro id t hit
      obtain ⟨prior,was,fields⟩ := after_.child.tasks _ _ hit
      exact ⟨prior,was,fields.1.symm⟩
    have fs := congrArg KernelData.fileSystem store.fields
    have later := ParentMemory.of_tables origins store.spaces fs store.backing
    exact ⟨savedFrame_iff.mp frame,old.pages.of_spaces ((pages.trans later.pages) src.machine.peerPages.2)
      (store.spaces.trans mem.spaces)⟩
  rcases (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply
    ProvableZdr.Gate.Proof.Extra.ChildTrack.reporter_number) held call with write | pause | group
  · have at_ := (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
    have pkt := markerWriteEntry held old.operands.2 at_ write
    obtain ⟨spaces,back⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply
      ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.marker_write_storage)
      src.machine other call gate pkt (write ▸ ran)
    exact .inr (finish ⟨spaces,back⟩ (transfer_pages src call other (by rw [write]; decide) ran))
  · obtain ⟨mem,pages⟩ := SameMemory.handler src.machine call (by rw [pause]; decide) ran
    exact .inr (finish mem pages)
  · exact .inl ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply
      ProvableZdr.Gate.Proof.Extra.ChildTrack.outside_of_exit) (exitGroup_target src.machine other pending group step).2)

end ProvableZdr.Gate.Proof.Sub.PreExec
