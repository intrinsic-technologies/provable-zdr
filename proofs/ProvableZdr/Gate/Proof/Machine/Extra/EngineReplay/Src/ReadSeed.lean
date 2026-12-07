import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.StdinRead
import LinuxUserProofs.VM.Launch
import ProvableZdr.Gate.LinuxLemmas.FileTable

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- The actual solo loader installs the one-buffer deployment stdin and clears
reserved slots even when the inherited table was shared. -/
theorem soloReadOpenSeed {loaded tid lim root sys user nrOpen body ports}
    (launch : Llama2c.LaunchFor engineElf loaded tid (Llama2c.deployment lim root sys user nrOpen)
      lim body sys user ports) :
    loaded.external.pipe? soloPorts.source = some {buffers := [⟨0,Llama2c.stdin sys user⟩]} ∧
    ∀ {t table}, loaded.external.task? tid = some t → loaded.external.fileTable? t.fileTable = some table →
      table.reserved = ∅ := by
  obtain ⟨exe,choice,_,_,built⟩ := launch.loaded
  -- lean-x86: `load_eq_build` names the interpreter the loader opened.
  obtain ⟨interpreter, built⟩ := VM.load_eq_build exe _ _ choice tid built
  rw [built]
  refine ⟨?_,?_⟩
  · change ((∅ : Std.TreeMap PipeId LinuxUser.Pipe).insert 0 _ |>.insert 1 _).get? 0 = _
    rfl
  · -- Nothing is reserved on lean-x86 (`LinuxLemmas.FileTable`).
    intro _ table _ _
    exact FileTable.reserved_eq table

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
