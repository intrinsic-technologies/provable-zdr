import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterWalk
import ProvableZdr.Gate.Proof.Machine.Extra.ChildPauseRetry

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack.ReporterStep
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Sub.ChildExecPath TwoProcessFrame

/-- Interrupting pause keeps the saved entry and the physical mapping, including the
registers that will be restored when the reporter is scheduled again. -/
theorem pause_frame {s u tid p j t e ans es} (held : Holds rules tid p (.reporter j) s) (mi : MachineInv s)
    (was : s.external.task? tid = some t) (blocked : t.phase = .blocked e .pause)
    (old : At s tid p) (step : Engine.step P s (.resume tid ans) = .next u es) :
    At u tid p ∧ ∀ b en, u.external.task? tid = some b → b.phase ≠ .interrupted en Syscalls.Errno.ERESTART_RESTARTBLOCK := by
  have off := Procs.blocked_off_current mi.procs.choose_spec.tasks was blocked
  obtain ⟨r,ran,target⟩ := ProvableZdr.Gate.Proof.Resume.resume_cases step
  obtain ⟨_,_,eq,_⟩ := pause_retry_kernel mi.pid1.noKvm was blocked off ran
  have kernel : u.external = afterSleepInterrupt s.external tid t e := (congrArg (fun v : KernelState => v.external) target).trans eq
  let after := {t with phase := Task.Phase.interrupted e .ERESTARTNOHAND}
  have hit : u.external.task? tid = some after := by rw [kernel]; change (KernelData.setTask _ tid _).task? tid = _; simp [task?_setTask,after]
  obtain ⟨_,same,bytes,_⟩ := pause_resume_row held mi was blocked step
  refine ⟨⟨⟨?_,⟨?_,?_⟩,fun q hq => old.1.stack _ (same ▸ hq),old.1.session.transport
    (fun q hq => ⟨q,same ▸ hq,rfl⟩) (fun _ _ _ => bytes _)⟩,old.2.of_saved same bytes⟩,?_⟩
  · apply old.1.memory.of_tables (by rw [kernel]; rfl) (by rw [kernel]; rfl)
    intro b hb
    cases Option.some.inj (hit.symm.trans hb)
    exact ⟨t,was,rfl⟩
  · intro b hb
    have cpu := old.1.cpu.cpu _ was
    rw [target]
    exact ⟨cpu.1.external _,cpu.2.external _⟩
  · intro b hb
    cases Option.some.inj (hit.symm.trans hb)
    have ready := old.1.cpu.thread _ was
    rw [blocked] at ready
    exact ready
  · intro b en hb ph
    cases Option.some.inj (hit.symm.trans hb)
    cases ph

end ProvableZdr.Gate.Proof.Extra.ChildTrack.ReporterStep
