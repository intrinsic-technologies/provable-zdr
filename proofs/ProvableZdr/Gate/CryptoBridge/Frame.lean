import LinuxUserProofs.Bridge.Ascon
import LinuxUserProofs.Process.InstructionFrame
import LinuxUserProofs.Process.ScheduleFrame
import LinuxUserProofs.Process.NetworkFrame
import ProvableZdr.Gate.LinuxLemmas.Fvpl

namespace ProvableZdr.Gate.CryptoBridge

open X86 X86Proofs X86.UserProcess LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open LinuxUserProofs.TwoProcessFrame

/-- For a suspended gate the registers reside in the task table. All byte comparisons
still use that task's address space, regardless of the selected address space. -/
structure Parked (tid : Tid) (watch : BitVec 64 → Prop) (r : X86.Machine.RamState)
    (s : KernelState) (ctx : Machine.ThreadContext) (space : AddressSpace) : Prop where
  away : s.external.current ≠ some tid
  task : ∃ t, s.external.task? tid = some t ∧ t.phase = .parked ctx ∧
    s.external.space? t.space = some space
  observes : Ascon.Observes watch r ctx space s.external.backing

/-- An ordinary child instruction with a checked disjoint footprint stutters the suspended
gate's RAM trace. It can write to its own backing. -/
theorem child_run {gate watch r ctx space s u es} (parked : Parked gate watch r s ctx space)
    (child : Tid) (ref : KernelData.UserExecution s.external child)
    (i : StepInputs) (selected : s.external.userExecution? child = some ref)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s)
    {pre : KernelState → Prop} {code : CodeMap} {effect : KernelState → Effect}
    (insn : StepEffectAt i.tsc i.pageFaultPresent pre code effect)
    (loaded : CodeIn code s) (admits : pre (attemptState s i.bits))
    (allowed : Machine.refusal (Attempt.fetch s.external) s.RIP = none)
    (disjoint : AvoidsSpace s.external space (effect (attemptState s i.bits)).components)
    (step : Engine.step Machine.Profile.platform s (.run i) = .next u es) :
    es = [] ∧ Parked gate watch r u ctx space := by
  obtain ⟨v, actual, ext, bytes, _⟩ := run_frame s child ref i selected ready insn loaded admits allowed disjoint
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans actual)
  obtain ⟨t, found, phase, mapped⟩ := parked.task
  refine ⟨rfl, { away := ?_, task := ⟨t, ?_, phase, ?_⟩,
                  observes := ⟨parked.observes.rip, parked.observes.regs,
                    parked.observes.direction, parked.observes.bytes.of_frame (fun a _ => bytes a.toNat)⟩ }⟩
  · rw [ext]; exact parked.away
  · rw [ext]; exact found
  · rw [ext]; exact mapped

end ProvableZdr.Gate.CryptoBridge
