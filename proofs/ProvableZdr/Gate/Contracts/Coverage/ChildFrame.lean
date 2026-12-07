import ProvableZdr.Gate.Contracts.Coverage.StackOwn
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
import ProvableZdr.Gate.Proof.Machine.ParentBss
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Coverage
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86Proofs CallSetup

theorem peer_run_context {h s w i u es ctx} (inv : Invariant installed h s w)
    (mi : MachineInv s) (idle : ¬Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (shown : Control.scrubContext s = some ctx) :
    Control.scrubContext u = some ctx := by
  have parked : ∃ t, s.external.task? pid1 = some t ∧ t.phase = .parked ctx := by
    cases lookup : s.external.task? pid1 with
    | none => simp [Control.scrubContext,lookup] at shown
    | some t =>
      cases ph : t.phase with
      | parked held =>
        have eq : held = ctx := by simpa [Control.scrubContext,lookup,ph,bind,Option.bind,pure] using shown
        exact ⟨t,rfl,eq ▸ ph⟩
      | user =>
        by_cases cur : s.external.current = some pid1
        · exact (idle ⟨cur,by simp [lookup,ph,Task.Phase.isUser]⟩).elim
        · simp [Control.scrubContext,lookup,ph,cur,guard,bind,Option.bind,pure] at shown
      | _ => simp [Control.scrubContext,lookup,ph,bind,Option.bind] at shown
  obtain ⟨t,lookup,ph⟩ := parked
  have away : s.external.current ≠ some pid1 := by
    intro cur
    obtain ⟨ref,atTask,same⟩ := taskAt?_of_task? lookup
    have missing : s.external.userExecution? pid1 = none := by
      simp [KernelData.userExecution?, atTask, same, ph, Task.Phase.isUser]
    simp [Engine.step,cur,missing] at step
  obtain ⟨⟨after,found,phase⟩,_⟩ :=
    Receive.run_other_keeps_parked inv mi ⟨t,lookup,ph⟩ away step
  simp [Control.scrubContext,found,phase]

end ProvableZdr.Gate.Proof.Coverage
