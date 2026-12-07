import ProvableZdr.Gate.Proof.Crypto.KeyCursor

namespace ProvableZdr.Gate.Proof.Crypto

open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open CryptoBridge Spec Spec.Gate
attribute [local instance] bodyBindings

/-- Actual prefixes from a fixed CALL. The count advances on owned instructions
(including individual REP iterations) and stays fixed on other kernel decisions.
The first caller return has no successor in this relation. -/
inductive KeyReach {text} (table : BodyTable text) (inside : Nat → Prop) (b : ReturnBoundary) (watch : BitVec 64 → Prop)
    (full small : RamState) (entry : KernelState) : Nat → RamState → RamState → KernelState → Prop where
  | entry : KeyReach table inside b watch full small entry 0 full small entry
  | peer {j r p k d u es} : KeyReach table inside b watch full small entry j r p k →
      (∀ i, d = .run i → k.external.current ≠ some pid1) →
      LinuxUser.Engine.step LinuxUser.Machine.Profile.platform k d = .next u es →
      KeyReach table inside b watch full small entry j r p u
  | owned {j r p k t q u i} : KeyReach table inside b watch full small entry j r p k →
      X86.Machine.step r = some (.next t) → X86.Machine.step p = some (.next q) →
      Ordinary pid1 k i u → Ascon.AtCPU watch t u → Ascon.AtCPU watch q u → FootprintFrame (table.evaluatedWrites k i) inside k u →
      t.external = (applyWrites r (table.evaluatedWrites k i)).external →
      q.external = (applyWrites p (table.evaluatedWrites k i)).external →
      ¬ (t.RIP = b.rip ∧ t.regValue .rsp = b.rsp) →
      KeyReach table inside b watch full small entry (j+1) t q u

/-- Normalize a reached body position to the two remaining raw paths. The exact
consumed count rules out choosing a later occurrence of the same PC in a loop. -/
theorem KeyReach.cursor {text} {table : BodyTable text} {inside b watch r₀ p₀ k₀ f g n m j r p k}
    (src : KeyCursor b watch f g n m r₀ p₀ k₀) (reached : KeyReach table inside b watch r₀ p₀ k₀ j r p k) :
    ∃ left right, n = j+left ∧ m = j+right ∧ KeyCursor b watch f g left right r p k := by
  induction reached with
  | entry => exact ⟨n, m, by omega, by omega, src⟩
  | peer _ other step ih =>
    obtain ⟨l,q,hl,hq,atSource⟩ := ih
    exact ⟨l,q,hl,hq,atSource.peer other step⟩
  | owned _ raw sub _ obs small frame _ _ away ih =>
    obtain ⟨_, _, hl, hq, atSource⟩ := ih
    obtain ⟨l, q, fullLen, smallLen, next⟩ := atSource.advance raw sub obs small frame.tables away
    exact ⟨l, q, by omega, by omega, next⟩

/-- Physical evidence at a reached row. The process effect may be the original
mid-REP effect on states with the hardware repeat bit cleared. -/
structure KeyOwned {text} (table : BodyTable text) (b : ReturnBoundary) (watch : BitVec 64 → Prop)
    (inside : Nat → Prop) (r p : RamState) (k : KernelState) (i : StepInputs)
    (t q : RamState) (u : KernelState) : Prop where
  bare : X86.Machine.step r = some (.next t)
  restricted : X86.Machine.step p = some (.next q)
  ordinary : Ordinary pid1 k i u
  fullCPU : Ascon.AtCPU watch t u
  smallCPU : Ascon.AtCPU watch q u
  readyAtReturn : t.RIP = b.rip → t.regValue .rsp = b.rsp → ReadyToStepAt 0 false u
  decoded : ∃ row, table.lookup k.RIP.toNat = some row ∧ HoldsBytes r.external r.RIP.toNat row.bytes ∧
    CodeIn (codeRange k.RIP row.bytes) k ∧
    ((row.effect (attemptState k i.bits)).Holds k u ∨ (row.effect (attemptState k i.bits)).Holds (clearRep k) (clearRep u))
  rawMemory : t.external = (applyWrites r (table.evaluatedWrites k i)).external
  smallMemory : q.external = (applyWrites p (table.evaluatedWrites k i)).external
  frame : FootprintFrame (table.evaluatedWrites k i) inside k u
  /-- The process is ready to step before the row, up to a pending REP iteration (the core
  readiness, which a mid-REP row has too). -/
  kernelReady : _root_.X86Proofs.ReadyToStepCore k

/-- The core readiness of a process ready to step. -/
theorem readyCore_of_readyAt {k : KernelState} (h : ReadyToStepAt 0 false k) :
    _root_.X86Proofs.ReadyToStepCore k :=
  letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings 0
  letI := LinuxUser.Attempt.translation false
  letI := LinuxUser.Attempt.delivery
  letI := LinuxUserProofs.memoryModel 0 false
  _root_.X86Proofs.ReadyToStep.readyToStepCore h

theorem KeyOwned.toCursorStep {text} {table : BodyTable text} {inside b watch r₀ p₀ k₀ j r p k t q u i}
    (here : KeyReach table inside b watch r₀ p₀ k₀ j r p k)
    (step : KeyOwned table b watch inside r p k i t q u) :
    BodyTable.CursorStep table pid1 b inside watch
      (fun a s => ∃ c : Nat × RamState, KeyReach table inside b watch r₀ p₀ k₀ c.1 a c.2 s) r t k u i := by
  obtain ⟨row, found, _, _, held⟩ := step.decoded
  refine ⟨step.bare, step.ordinary, step.fullCPU, step.readyAtReturn, ⟨row, found, held⟩, step.frame, ?_⟩
  intro away
  exact ⟨(j+1, q), here.owned step.bare step.restricted step.ordinary step.fullCPU step.smallCPU step.frame
    step.rawMemory step.smallMemory away⟩

end ProvableZdr.Gate.Proof.Crypto
