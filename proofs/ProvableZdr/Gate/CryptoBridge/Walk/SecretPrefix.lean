import ProvableZdr.Gate.CryptoBridge.Walk.SecretGuardBlock
import ProvableZdr.Gate.CryptoBridge.Walk.SecretInputBlock
import ProvableZdr.Gate.Proof.Crypto.KeyPrologue

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
attribute [local instance] bodyBindings

private abbrev inside (e : Edge) := Wrapper.secretKey.writeFootprint (CryptoImage.p256.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

/-- Pair PID 1 with both raw executions from the secret-key CALL through the
last input-copy store. Every accepted interleaving preserves readiness at the
boundary where the wrapper prepares its nested call. -/
theorem secret_prefix {h e ret state initial input}
    (v : EntryView e.after initial) (reached : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (entry : e.after.RIP.toNat = secretOp.entry) (machine : MachineReady initial)
    (valid : secretOp.valid initial input) (obs : secretOp.observed e.after input) (fp : Footprint v .p256) :
    let reachedAt := KeyReach table (inside e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
    (∀ {j r p k}, reachedAt j r p k → j < 37 → ∀ i, ∃ t q u,
      KeyOwned table (returnBoundary initial) v.watch (inside e) r p k i t q u) ∧
    (∀ {r p k}, reachedAt 37 r p k → KeyReady GuardOp.live r p k) := by
  obtain ⟨_, _, run⟩ := Proof.Crypto.secretKeyFromBytes.1 initial input machine valid
  obtain ⟨_, _, src⟩ := keyCursorAtCall .secretKey input (by decide) v reached ep call machine valid fp run
  have guards := secret_guard_prefix v reached ep call entry machine valid obs fp src
  obtain ⟨start, prior, guarded, trace⟩ := secret_input_at_23 machine valid
  have boundary {r p k} (here : KeyReach table (inside e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after 23 r p k) : KeyReady GuardOp.live r p k := guards.1 here (by decide) (by decide)
  constructor
  · intro j r p k here hi i
    by_cases save : j < 6
    · exact keySaveRows .secretKey input (by decide) v reached ep call entry machine valid fp here save i
    by_cases allocate : j = 6
    · subst j
      obtain ⟨_, _, _, _, cur⟩ := here.cursor src
      obtain ⟨t, q, u, owned, _⟩ := reachedAllocation .secretKey input (by decide) v reached ep call entry
        machine valid fp here cur i
      exact ⟨t, q, u, owned⟩
    by_cases arena : j < 13
    · exact (secret_arena_prefix v reached ep call entry machine valid obs fp src).2 here (by omega) arena i
    by_cases guard : j < 23
    · exact guards.2 here (by omega) guard i
    obtain ⟨ready, source⟩ := secret_input_block v reached ep call machine valid obs fp src guarded prior
      trace boundary here (by omega) (by omega)
    obtain ⟨tick, rfl⟩ := Nat.exists_eq_add_of_le (show 23 ≤ j by omega)
    obtain ⟨t, q, u, owned, _⟩ := secret_input_block_step v reached ep call machine valid obs fp src guarded
      prior trace (by omega) here ready source i
    exact ⟨t, q, u, owned⟩
  · intro r p k here
    exact (secret_input_block v reached ep call machine valid obs fp src guarded prior trace boundary
      here (by decide) (by decide)).1

end ProvableZdr.Gate.CryptoBridge.P256Body
