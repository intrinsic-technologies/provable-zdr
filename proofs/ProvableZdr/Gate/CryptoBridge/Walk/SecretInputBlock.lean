import ProvableZdr.Gate.CryptoBridge.Walk.SecretInputLoads
import ProvableZdr.Gate.CryptoBridge.Walk.BlockReady

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
attribute [local instance] bodyBindings

private abbrev copyInside (e : Edge) := Wrapper.secretKey.writeFootprint (CryptoImage.p256.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

private abbrev markedCopy (initial start : RamState) :=
  _root_.Crypto.StoreTrace (_root_.Crypto.BlockRow.restrict P256.Proofs.SecretKeyWrapper.Copy.runRows
    table.guardedRamWrites?) (returnBoundary initial) start 14 ((Component.mem (stackPtr initial - 144) 32).Covers)

/-- At any of the fourteen raw input-copy positions the same reached prefix
supplies a measured load or store. The next pair preserves RSI and live flags. -/
theorem secret_input_block_step {h e ret cursor initial input f g n m before start tick r p k live}
    (v : EntryView e.after initial) (reached : Reached installed h e.before)
    (ep : Endpoint installed h e.before cursor) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : secretOp.valid initial input) (obs : secretOp.observed e.after input)
    (fp : Footprint v .p256) (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entry : P256.Proofs.SecretKeyWrapper.GuardedEntry initial start input)
    (prior : Advances (returnBoundary initial) before initial start) (trace : markedCopy initial start)
    (index : tick < 14) (here : KeyReach table (copyInside e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after (before+tick) r p k)
    (ready : KeyReady live r p k) (source : r.regValue .rsi = start.regValue .rsi) (i : StepInputs) :
    ∃ t q u, KeyOwned table (returnBoundary initial) v.watch (copyInside e) r p k i t q u ∧
      KeyReady live t q u ∧ t.regValue .rsi = start.regValue .rsi := by
  obtain ⟨_, _, _, _, cur⟩ := here.cursor src
  obtain ⟨marked, row, found, rr, guard, _⟩ := here.atBlockSite prior trace index
  rw [cur.fullCPU.rip] at found marked
  have keep {t q u} (owned : KeyOwned table (returnBoundary initial) v.watch (copyInside e) r p k i t q u) :
      t.regValue .rsi = start.regValue .rsi := by
    obtain ⟨measured, pos, stable⟩ := secretInput_keepsRSI marked
    exact (owned.keepsRegister cur.fullCPU pos 6 (stable _)).trans source
  rcases secretInput_classified marked with store | ⟨off, x, member, position⟩
  · obtain ⟨t, q, u, word, tr, qr, ur, tf, qf, _⟩ := secret_input_store_step v reached ep call machine valid fp
      src prior trace index here store ready.shadow ready.kernel ready.flags ready.shadowFlags i
    exact ⟨t, q, u, word, ⟨tr, qr, ur, tf, qf⟩, keep word⟩
  · obtain ⟨link, fits, base⟩ := secretInputLoad_registered member
    obtain ⟨measured, lookup, checked, _⟩ := link.row
    change x.pc = k.RIP at position
    cases Option.some.inj (((position ▸ lookup) : table.lookup k.RIP.toNat = some measured).symm.trans found)
    rw [checked.raw] at guard
    have watched (j) (hj : j < x.bits/8) : v.watch (x.addr r + BitVec.ofNat 64 j) := by
      rw [base, source, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact secret_input_watched v fp valid obs entry (off+j) (by omega)
    obtain ⟨t, q, u, load, tr, qr, ur, tf, qf, _⟩ := ScalarLoad.reached (w := .secretKey) (by decide)
      v reached ep call machine valid fp src here link position.symm ⟨guard.read.low, guard.read.mem⟩ watched
      ready.flags ready.shadowFlags rr ready.shadow ready.kernel i
    exact ⟨t, q, u, load, ⟨tr, qr, ur, tf, qf⟩, keep load⟩

/-- Every reached prefix of the copy retains physical readiness, agreement on
the live flags and the original source pointer, including after peer steps. -/
theorem secret_input_block {h e ret cursor initial input f g n m before start live}
    (v : EntryView e.after initial) (reached : Reached installed h e.before)
    (ep : Endpoint installed h e.before cursor) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : secretOp.valid initial input) (obs : secretOp.observed e.after input)
    (fp : Footprint v .p256) (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entry : P256.Proofs.SecretKeyWrapper.GuardedEntry initial start input)
    (prior : Advances (returnBoundary initial) before initial start) (trace : markedCopy initial start)
    (boundary : ∀ {r p k}, KeyReach table (copyInside e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after before r p k → KeyReady live r p k)
    {j r p k} (here : KeyReach table (copyInside e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after j r p k) (lo : before ≤ j) (hi : j ≤ before+14) :
    KeyReady live r p k ∧ r.regValue .rsi = start.regValue .rsi := by
  apply here.blockInduction src (holds := fun _ a b s => KeyReady live a b s ∧ a.regValue .rsi = start.regValue .rsi)
    _ _ _ lo hi
  · intro a p k here
    have eq := Option.some.inj (here.rawAdvances.1.symm.trans prior)
    cases eq
    exact ⟨boundary here, rfl⟩
  · intro j a p k u same state
    exact ⟨state.1.peer same, state.2⟩
  · intro j a p k min max here state i
    obtain ⟨tick, rfl⟩ := Nat.exists_eq_add_of_le min
    exact secret_input_block_step v reached ep call machine valid obs fp src entry prior trace (by omega) here state.1 state.2 i

end ProvableZdr.Gate.CryptoBridge.P256Body
