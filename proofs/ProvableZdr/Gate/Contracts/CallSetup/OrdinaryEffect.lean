import LinuxUserProofs.Bridge.Call
import LinuxUserProofs.Step.Effect

namespace ProvableZdr.Gate.Proof.CallSetup
open LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess
open X86.Machine X86.Helpers LinuxUser.Machine LinuxUserProofs.Platform

/-- Recognize a completed user attempt from the checked instruction effect
and the actual engine edge, including the decision's oracle inputs. -/
theorem ordinary_of_accepted_effect {s i u es tid} (task : KernelData.UserExecution s.external tid)
    (live : s.external.userExecution? tid = some task) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s)
    {pre : KernelState → Prop} {code : CodeMap} {eff : KernelState → Effect}
    (model : StepEffectAt i.tsc i.pageFaultPresent pre code eff)
    (bytes : CodeIn code s) (guard : pre (attemptState s i.bits)) (good : refusal (Attempt.fetch s.external) s.RIP = none)
    (run : Engine.step Profile.platform s (.run i) = .next u es) : Ordinary tid s i u := by
  letI : Bindings := Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  obtain ⟨v,step,done,writes⟩ := model (attemptState s i.bits) (ready.attemptState i.bits) bytes guard
  have same : SameTasks s.external v.external := by
    obtain ⟨_,backing⟩ := writes.agrees.grow
    exact SameTasks.of_backing backing
  have ordinary : Ordinary tid s i v := ⟨task,live,run_of_step Profile.platform s v task i
    (ReadyToStep.model (s := s) ready).cpl good step (classify_of_ready task done same)⟩
  exact (Step.Result.next.inj (ordinary.step.symm.trans run)).1 ▸ ordinary

end ProvableZdr.Gate.Proof.CallSetup
