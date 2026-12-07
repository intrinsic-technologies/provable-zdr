import ProvableZdr.Gate.Proof.Machine.IoctlPending
import ProvableZdr.Gate.Census.RunCensus
import ProvableZdr.Gate.Proof.Machine.Pid1Frame
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Fields.IoctlPending
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- An instruction of PID 1 can create a pending ioctl only at the measured NSM row. -/
private theorem run {h s w u es i} (inv : Invariant installed h s w) (mi : MachineInv s)
    (ctx : Coverage.Pid1Ctx u) (step : Engine.step P s (.run i) = .next u es) :
    Coverage.IoctlPending u := by
  intro t e found nr saved
  by_cases selected : Control.selected s
  · rcases Census.run_pid1_direct inv selected step t found with
      user | ⟨entry, pending, issued⟩ | ⟨trap, trapped⟩ | ⟨work, exiting⟩
    · rcases saved with calling | ⟨_, blocked⟩ <;> simp_all
    · rw [pending] at saved
      rcases saved with equal | ⟨_, impossible⟩
      · cases Task.Phase.syscall.inj equal
        have measured := ctx.2 t found
        rw [pending] at measured
        exact ⟨Coverage.IoctlPending.issueCurrent inv selected step issued.ret measured nr, pending⟩
      · contradiction
    · rcases saved with calling | ⟨_, blocked⟩ <;> simp_all
    · rcases saved with calling | ⟨_, blocked⟩ <;> simp_all
  · exact Coverage.IoctlPending.of_frame inv mi mi.ioctlPending (Pid1Phase.run_other inv mi selected step) step found nr saved

/-- Preserve the selected pending ioctl across every accepted decision. -/
theorem step {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (ctx : Coverage.Pid1Ctx u) (accepted : Engine.step P s d = .next u es) :
    Coverage.IoctlPending u := by
  cases d with
  | run i => exact run inv mi ctx accepted
  | reply answers => exact Coverage.IoctlPending.of_frame inv mi mi.ioctlPending (Pid1Phase.reply inv mi accepted) accepted
  | resume tid answers => exact Coverage.IoctlPending.of_frame inv mi mi.ioctlPending (Pid1Phase.resume inv mi accepted) accepted
  | schedule tid => exact Coverage.IoctlPending.of_frame inv mi mi.ioctlPending (Pid1Phase.schedule inv mi accepted) accepted
  | network id event =>
    have view := Pid1View.network accepted
    intro t e row nr saved
    exact Coverage.IoctlPending.of_same mi.ioctlPending (view.task pid1) view.current row nr saved
  | trigger id answers => exact (Pid1Phase.trigger inv mi accepted).elim
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => exact (Pid1Phase.reapExternal inv mi accepted).elim

end ProvableZdr.Gate.Proof.Fields.IoctlPending
