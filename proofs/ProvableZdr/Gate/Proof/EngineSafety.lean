import ProvableZdr.Gate.Proof.BootModel
import ProvableZdr.Gate.LinuxLemmas.SpecSafety
import ProvableZdr.Llama2c.ZeroDataRetention

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- The pipe-engine prefix theorem consumed by both gate proofs: the `PrefixConfined` conjunct of
`Llama2c.zero_data_retention`, read off as the engine proof's own `Engine.prefixSafe` reads it
(`ProvableZdr.Llama2c.Composition`). Main declares `Engine.prefixSafe (h : Llama2c.Composition.Parts)`
under the gate's old name, so the closed form is `Engine.prefixConfined`. -/
theorem Engine.prefixConfined : Llama2c.PrefixConfined engineElf :=
  ProvableZdr.Llama2c.zero_data_retention.2.2.1

def Engine.PrefixReadDescriptorPresent : Prop :=
  ∀ {loaded tid l lim body sys user ports}, Llama2c.LaunchFor engineElf loaded tid l lim body sys user ports →
    ∀ ds, let tr := Ladder.trace P loaded ds
      tr.ending = .exhausted → ∀ {answers u es c},
      Engine.step P tr.state (.reply answers) = .next u es →
      (Edge.mk tr.state (.reply answers) u es).call = some c →
      c.tid = tid → (c.nr = 0 ∨ c.nr = 19) →
      ∃ f, descriptorFile? tr.state tid (c.args.arg1.setWidth 32).toNat = some f

/-- The engine opens each input before reading it, so every read or readv issued on an isolated
prefix names a present descriptor: `Llama2c.prefix_read_descriptor_present`. -/
theorem Engine.prefixReadDescriptorPresent : Engine.PrefixReadDescriptorPresent :=
  ProvableZdr.Llama2c.prefix_read_descriptor_present

/-- The solo execution admits the same next child decision, including its
stopping outcome. The preceding decisions must not have terminated the trace. -/
structure StopReplay (h : List Edge) (s : KernelState) (d : Decision)
    (stop : Step.Result) : Prop where
  projected : ∃ b boot, ∃ (i : Nat), ∃ q run req weights loaded final ds,
    BootOk installed gateElf b ∧
    sBoot installed gateElf b = some boot ∧
    (∃ decisions, (trace boot decisions).edges = h) ∧
    (monitor installed ⟨h,none⟩).attempts[i]? = some q ∧
    childProjection ⟨h,none⟩ q = some run ∧ (Edge.mk s d s []).actor = some run.tid ∧
    runqLaunch gateElf b req weights run loaded ∧
    Replay run.tid run.sink soloPorts.sink loaded run.steps final true ∧
    (Ladder.trace P loaded ds).state = final ∧ (Ladder.trace P loaded ds).ending = .exhausted ∧
    Engine.step P final d = stop

private theorem continue_trace {s : KernelState} (ds : List Decision) (d : Decision)
    (live : (Ladder.trace P s ds).ending = .exhausted) :
    (Ladder.trace P s (ds ++ [d])).ending =
      (Ladder.trace P (Ladder.trace P s ds).state [d]).ending := by
  induction ds generalizing s with
  | nil => rfl
  | cons first rest ih =>
    cases hs : Engine.step P s first <;> simp only [Ladder.trace, hs] at live
    all_goals try contradiction
    case next u events =>
      split at live
      · contradiction
      · rename_i going
        simpa only [List.cons_append, Ladder.trace, hs, going, Bool.false_eq_true, ite_false] using ih live

theorem StopReplay.safe {h s d result} (replay : StopReplay h s d result)
    (engine : Llama2c.PrefixConfined engineElf) :
    (∀ g, result ≠ .gap g) ∧ ∀ why, result ≠ .brokenInvariant why := by
  obtain ⟨b, boot, i, q, run, req, weights, loaded, final, ds, _, _, _, _, _, actor, launch, _, state, live, step⟩ :=
    replay.projected
  have certified := launch.2.1
  have passive : PassiveOutsideList (ds ++ [d]) :=
    LinuxLemmas.passive_append (LinuxLemmas.passive_of_exhausted live) (LinuxLemmas.passive_singleton (LinuxLemmas.passive_of_actor actor))
  obtain ⟨safe, unbroken, _⟩ := engine _ _ _ _ _ _ _ _ certified (ds ++ [d]) passive
  have suffix := continue_trace ds d live
  rw [state] at suffix
  constructor
  · intro g eq
    apply safe g
    simpa [Ladder.trace, step, eq] using suffix
  · intro why eq
    apply unbroken why
    simpa [Ladder.trace, step, eq] using suffix

end ProvableZdr.Gate.Proof
