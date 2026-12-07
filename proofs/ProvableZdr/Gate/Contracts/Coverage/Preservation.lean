import ProvableZdr.Gate.Contracts.Coverage.PhaseKept
import ProvableZdr.Gate.Contracts.CallSetup.LiveFrames
import ProvableZdr.Gate.Contracts.CallSetup.ExternalReap

namespace ProvableZdr.Gate.Proof.Coverage
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CallSetup

theorem pid1Stack_network {h : List Edge} {s u : KernelState} {id event es}
    (old : Pid1Stack s)
    (step : Engine.step P s (.network id event) = .next u es) :
    Pid1Stack u := by
  rcases old with ⟨⟨past, reached, live, ret⟩, caller⟩
  obtain ⟨live', _⟩ := LiveFrames.network live step
  have view := congrArg EngineProjection.EngineSocketView.machine
    (EngineProjection.network_view step)
  change EngineProjection.withoutNetworkObjects u =
    EngineProjection.withoutNetworkObjects s at view
  have rip : u.RIP = s.RIP := by
    simpa [EngineProjection.withoutNetworkObjects, X86.State.regValue] using
      congrArg (fun z : KernelState => z.RIP) view
  have sp : stackPtr u = stackPtr s := by
    simpa [EngineProjection.withoutNetworkObjects, stackPtr] using
      congrArg (fun z : KernelState => stackPtr z) view
  have current : u.external.current = s.external.current := by
    have same := congrArg (fun z : KernelState => z.external.current) view
    simpa [EngineProjection.withoutNetworkObjects, KernelData.task?] using same
  have tasks : u.external.task? pid1 = s.external.task? pid1 := by
    have same := congrArg (fun z : KernelState => z.external.task? pid1) view
    change u.external.tasks.get? pid1 = s.external.tasks.get? pid1 at same
    exact same
  have push : pushAddr u = pushAddr s := by
    change stackPtr u - 8 = stackPtr s - 8
    rw [sp]
  have active : Control.selected s ↔ Control.selected u := by
    constructor <;> intro selected
    · refine ⟨?_, ?_⟩
      · simpa [Control.selected, current] using selected.1
      · simpa [Control.selected, tasks] using selected.2
    · refine ⟨?_, ?_⟩
      · simpa [Control.selected, current] using selected.1
      · simpa [Control.selected, tasks] using selected.2
  let edge : Edge := ⟨s,.network id event,u,es⟩
  have keep : stackChange edge = .keep :=
    stackChange_of_nonrun (by intro i impossible; cases impossible)
  refine ⟨⟨past ++ [edge], reached.snoc step, live', ?_⟩, ?_⟩
  · rw [callStack_snoc, keep]
    intro selected lo hi opcode
    simpa [sp, adjustStack] using ret (active.mpr selected)
      (by simpa [rip] using lo) (by simpa [rip] using hi)
      (by simpa [rip] using opcode)
  · intro selected source
    simpa [push] using caller (active.mpr selected) (by simpa [rip] using source)

theorem pid1Ctx_network {h : List Edge} {s u : KernelState} {id event es}
    (old : Pid1Ctx s)
    (step : Engine.step P s (.network id event) = .next u es) :
    Pid1Ctx u := by
  have view := congrArg EngineProjection.EngineSocketView.machine
    (EngineProjection.network_view step)
  change EngineProjection.withoutNetworkObjects u =
    EngineProjection.withoutNetworkObjects s at view
  have same : u.external.task? pid1 = s.external.task? pid1 := by
    have tasks := congrArg (fun z : KernelState => z.external.task? pid1) view
    change u.external.tasks.get? pid1 = s.external.tasks.get? pid1 at tasks
    exact tasks
  have current : u.external.current = s.external.current := by
    have same := congrArg (fun z : KernelState => z.external.current) view
    simpa [EngineProjection.withoutNetworkObjects, KernelData.task?] using same
  refine old.of_kept (.of_lookup same) (fun e it row => old.sendWaitNumber e it ?_) ?_
  · simpa only [WaitingAt, same] using row
  · intro selected
    have flags := congrArg (fun z : KernelState => z.RFLAGS.DF) view
    change u.RFLAGS.DF = s.RFLAGS.DF at flags
    exact flags.trans (old.df ⟨current ▸ selected.1, same ▸ selected.2⟩)

end ProvableZdr.Gate.Proof.Coverage
