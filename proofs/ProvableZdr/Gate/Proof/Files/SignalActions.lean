import ProvableZdr.Gate.Proof.Files.AttemptProcesses

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- Every registered disposition is default or ignored. -/
def defaultActions (k : KernelData) : Prop := ∀ pid p, k.process? pid = some p → ∀ sig,
  (p.action sig).handler = Signal.SIG_DFL ∨ (p.action sig).handler = Signal.SIG_IGN

theorem after_exec_actions (limits ignored sig) :
    ((Process.afterExec limits ignored).action sig).handler = Signal.SIG_DFL ∨
      ((Process.afterExec limits ignored).action sig).handler = Signal.SIG_IGN := by
  let admissible (actions : Std.TreeMap Nat Signal.Action compare) : Prop :=
    ∀ n, (actions.getD n {}).handler = Signal.SIG_DFL ∨ (actions.getD n {}).handler = Signal.SIG_IGN
  have all : admissible (Process.afterExec limits ignored).signalActions := by
    unfold Process.afterExec
    apply List.foldlRecOn (motive := admissible)
    · intro n; exact .inl rfl
    · intro table prior key _
      try dsimp only
      split
      · intro n
        simp only [Std.TreeMap.getD_eq_getD_getElem?,Std.TreeMap.getElem?_insert]
        split
        · exact .inr rfl
        · simpa only [Std.TreeMap.getD_eq_getD_getElem?] using prior n
      · exact prior
  exact all sig

theorem boot_default_actions {b s} (loaded : sBoot installed gateElf b = some s) : defaultActions s.external := by
  obtain ⟨arg,cfg,choice,_,initial,_⟩ := (Control.ImageLayout.boot loaded).source
  change s = Loader.build P Qemu.image arg cfg choice pid1 at initial
  subst s
  intro id proc present sig
  change ((∅ : Std.TreeMap ProcessId Process).insert pid1.toProcessId _)[id]? = some proc at present
  rw [Std.TreeMap.getElem?_insert] at present
  split at present
  · cases present
    exact after_exec_actions cfg.keptLimits cfg.inherited.ignoredSignals sig
  · contradiction

private theorem change_actions {k : KernelData} (old : defaultActions k) (id : ProcessId)
    (f : Process → Process) (same : ∀ p, (f p).signalActions = p.signalActions) :
    defaultActions (k.modifyProcess id f) := by
  intro key proc found sig
  change (k.processes.modify id f)[key]? = some proc at found
  rw [Std.TreeMap.getElem?_modify] at found
  split at found
  · obtain ⟨prior,was,rfl⟩ := Option.map_eq_some_iff.mp found
    simpa only [Process.action,same] using old id prior was sig
  · exact old key proc found sig

/-- Dequeuing a shared signal leaves all installed dispositions in place. -/
theorem defaultActions.dequeue {k : KernelData} (old : defaultActions k) (id info) :
    defaultActions (k.modifyProcess id fun p => {p with sharedPending := p.sharedPending.erase info}) :=
  change_actions old id _ (fun _ => rfl)

end ProvableZdr.Gate.Proof.Files
