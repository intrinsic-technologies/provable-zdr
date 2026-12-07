import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryNotify
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Step
import ProvableZdr.Gate.Proof.Files.WeightsWriteTasks

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.DefaultChildSignal
open Spec Spec.Gate LinuxUser LinuxUserProofs

theorem boot {b s} (loaded : sBoot installed gateElf b = some s) : DefaultChildSignal s.external := by
  intro p found
  have empty := Files.weights_boot_signal_actions loaded p found
  generalize eq : p.signalActions = actions at empty ⊢
  obtain ⟨⟨tree, wf⟩⟩ := actions
  cases tree <;> first | rfl | contradiction

theorem of_processes {k u : KernelData} (old : DefaultChildSignal k) (eq : u.processes = k.processes) :
    DefaultChildSignal u := fun p hit => old p (by simpa only [KernelData.process?,eq] using hit)

private theorem of_actions {k u : KernelData} (old : DefaultChildSignal k)
    (f : ∀ g, u.process? .namespaceInit = some g → ∃ p, k.process? .namespaceInit = some p ∧
        g.signalActions = p.signalActions) : DefaultChildSignal u := by
  intro g hit
  obtain ⟨p,row,actions⟩ := f g hit
  exact actions.trans (old p row)

theorem schedule_rows {k u : KernelData} (old : DefaultChildSignal k) (kept : ScheduleRows.Kept k u) :
    DefaultChildSignal u := by
  apply of_actions old
  intro g hit
  have row := kept.groups .namespaceInit
  rw [hit,Option.map_some] at row
  obtain ⟨p,was,view⟩ := Option.map_eq_some_iff.mp row.symm
  exact ⟨p,was,(congrArg Prod.fst view).symm⟩

theorem departs {k u : KernelData} (old : DefaultChildSignal k) (steps : Departs k u) :
    DefaultChildSignal u := by
  apply of_actions old
  intro g hit
  obtain ⟨p,was,actions,_⟩ := steps.groups _ _ hit
  exact ⟨p,was,actions⟩

theorem run {s u : KernelState} {i es} (old : DefaultChildSignal s.external) (mi : MachineInv s)
    (step : Engine.step P s (.run i) = .next u es) : DefaultChildSignal u.external := by
  rcases Files.run_relation_or_trapped (fun k v => v.processes = k.processes)
    (fun i t ran => (Files.attempt_processes ProvableZdr.Gate.FrameProofs.generatedPlatformFrame i t ran).2.1)
    (fun _ _ same => same) step with same | ⟨_,task,_,_,ref,_,_,ran,_,same,edge⟩
  · exact of_processes old same
  · obtain ⟨proc,sig,_,_,rfl⟩ := accepted_trap_groupExit mi task ran ref edge
    exact schedule_rows (of_processes old same) (ScheduleRows.group_exit _ _ proc _ _)

theorem network {s u : KernelState} {id ev es} (old : DefaultChildSignal s.external)
    (step : Engine.step P s (.network id ev) = .next u es) : DefaultChildSignal u.external := by
  have m := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step)
  have groups := congrArg (fun v : KernelState => v.external.processes) m
  exact of_processes old groups

end ProvableZdr.Gate.Proof.Extra.KernelStop.DefaultChildSignal
