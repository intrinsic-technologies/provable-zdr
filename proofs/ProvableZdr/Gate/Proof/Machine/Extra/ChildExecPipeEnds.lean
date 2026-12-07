import ProvableZdr.Gate.Contracts.Launch.ExecPipes
import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecCwd
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Exec

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- A surviving pipe writer already had write access to that pipe. -/
theorem keeps_no_writer {s u : KernelState} (files : FilesKept s.external u.external) {pipe}
    (closed : s.external.pipeHasWriter pipe = false) : u.external.pipeHasWriter pipe = false := by
  cases late : u.external.pipeHasWriter pipe with
  | false => rfl
  | true =>
    obtain ⟨id,f,opened,kind,mode⟩ := ExecPipes.openFile_of_writer late
    obtain ⟨old,prior,status,target⟩ := files.opened id f opened
    have orig : old.target = .pipe pipe := by
      rw [kind] at target
      rcases target with same | ⟨_,_,bad,_⟩ | ⟨_,_,bad,_⟩ | ⟨_,_,bad,_⟩
      · exact same.symm
      all_goals cases bad
    have writable : old.Writable := by
      simpa only [OpenFile.Writable,OpenFile.hasFlag,status] using mode
    rw [ExecPipes.writer_of_openFile prior orig writable] at closed
    contradiction

/-- The exec handler can close descriptions and signal delivery can update
the child, while neither step introduces a writer on a closed input pipe. -/
theorem exec_keeps_no_writer {s u : KernelState} {answers es tid pipe} (mi : MachineInv s)
    (hit : executed ⟨s,.reply answers,u,es⟩ tid = true) (step : Engine.step P s (.reply answers) = .next u es)
    (closed : s.external.pipeHasWriter pipe = false) : u.external.pipeHasWriter pipe = false := by
  obtain ⟨ref,_,_,_,_⟩ := pending_at_exec mi hit
  obtain ⟨call,r,ip,sp,_,nr,run,_,done_⟩ :=
    KernelFrame.executed_handler mi step hit (pendingSyscall_lookup ref).2.1
  have result := KernelFrame.childExecveFilesFilters mi call nr run
  have after := KernelFrame.completion result.1.1.ready result.2 done_
  exact keeps_no_writer (result.1.2.2.1.trans after.child.files) closed

end ProvableZdr.Gate.Proof.Extra.ChildTrack
