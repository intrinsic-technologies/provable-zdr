import ProvableZdr.Gate.Proof.Crypto.KeyRowSteps
import ProvableZdr.Gate.Proof.Crypto.KeySaves

namespace ProvableZdr.Gate.Proof.Crypto

open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open CryptoBridge Spec Spec.Gate
attribute [local instance] bodyBindings

/-- Normalize both bare states at every reached position through the last prologue
save. Peer transitions do not consume an instruction. Determinism identifies each
stored physical successor with the one produced by the save rule. -/
theorem KeyReach.saveStates {w sp b watch inside r₀ p₀ k₀ j r p k} (key : (operation w).2.image ≠ .aesGcm)
    (full : KeySaveState w sp watch 0 r₀ k₀) (small : KeySaveState w sp watch 0 p₀ k₀)
    (lo : 0x408000 + w.stackBudget ≤ sp) (hi : sp ≤ 0x555000)
    (reach : KeyReach (keyBodyTable w key) inside b watch r₀ p₀ k₀ j r p k) (bound : j ≤ w.saves.length) :
    KeySaveState w sp watch j r k ∧ KeySaveState w sp watch j p k := by
  induction reach with
  | entry => exact ⟨full, small⟩
  | peer _ other step ih =>
    obtain ⟨left, right⟩ := ih bound
    exact ⟨left.peer other step, right.peer other step⟩
  | @owned j r p k t q u i _ first second linux _ _ _ _ _ _ ih =>
    obtain ⟨left, right⟩ := ih (by omega)
    have index : j < w.saves.length := by omega
    have next {r t} (state : KeySaveState w sp watch j r k) (step : X86.Machine.step r = some (.next t)) :
        KeySaveState w sp watch (j+1) t u := by
      obtain ⟨_, t', u', _, bare, physical, _, state'⟩ := state.step key ⟨j,index⟩ lo hi i
      cases Option.some.inj (step.symm.trans bare)
      cases (Step.Result.next.inj (linux.step.symm.trans physical.step)).1
      exact state'
    exact ⟨next left first, next right second⟩

/-- The per-image row obligation is discharged on every prologue save of all six
key wrappers, for every reached prefix and every choice of the next Linux input. -/
theorem keySaveRows {h e ret cursor r b j a p k} (w : Wrapper) (args : (operation w).1)
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after r)
    (reached : Reached installed h e.before) (endpoint : Endpoint installed h e.before cursor)
    (call : CryptoCall (operation w).2.image e ret) (entry : e.after.RIP.toNat = (operation w).2.entry)
    (machine : MachineReady r) (valid : (operation w).2.valid r args) (fp : Footprint v (operation w).2.image)
    (reach : KeyReach (keyBodyTable w key)
      (w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
      b v.watch r (runnerRAM v) e.after j a p k) (index : j < w.saves.length) (i : StepInputs) :
    ∃ t q u, KeyOwned (keyBodyTable w key) b v.watch
      (w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
      a p k i t q u := by
  have d := deploymentAtCall reached endpoint call
  obtain ⟨lo, hi, full⟩ := initialSaves w args key v endpoint call entry d machine valid
  obtain ⟨_, _, small⟩ := initialSaves w args key (runnerView v) endpoint call entry d
    (runnerRAM_ready v machine) (keyRunnerValid w key fp machine valid)
  obtain ⟨original, filtered⟩ := reach.saveStates key full small lo hi (Nat.le_of_lt index)
  obtain ⟨row, t, u, found, bare, linux, held, mem, bytes, code, frame, next⟩ :=
    original.stepRow key ⟨j,index⟩ lo hi i
  obtain ⟨row', q, u', found', sub, second, _, smallMem, _, _, _, subNext⟩ :=
    filtered.stepRow key ⟨j,index⟩ lo hi i
  cases Option.some.inj (found'.symm.trans found)
  cases (Step.Result.next.inj (second.step.symm.trans linux.step)).1
  have evaluated : (keyBodyTable w key).evaluatedWrites k i = row.writes k i := by
    simp only [BodyTable.evaluatedWrites, BodyTable.writes_of_lookup found, Option.getD_some, BodyRule.writes]
  have sp : (stackPtr e.after).toNat + 8 = (stackPtr e.before).toNat := call.stack
  exact ⟨t, q, _, bare, sub, linux, next.observed, subNext.observed, fun _ _ => next.readyLinux,
    ⟨row, found, bytes, code, .inl held⟩, evaluated.symm ▸ mem, evaluated.symm ▸ smallMem,
    evaluated.symm ▸ saveCallerFrame frame _ (by omega),
    readyCore_of_readyAt original.readyLinux⟩

end ProvableZdr.Gate.Proof.Crypto
