import ProvableZdr.Gate.CryptoBridge.Walk.StackBounds
import ProvableZdr.Gate.CryptoBridge.Walk.SecretInput
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarStoreReached
import ProvableZdr.Gate.CryptoBridge.Walk.P256ScalarStores

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
attribute [local instance] bodyBindings

/-- The seven measured stores in the secret-key input copy. -/
def secretInputStorePCs : List (BitVec 64) :=
  [0x101a64, 0x101a6b, 0x101a77, 0x101a80, 0x101a89, 0x101a92, 0x101a96]

private theorem secretMoveAt {pc} (site : pc ∈ secretInputStorePCs) :
    ∃ (x : ScalarStore) (source : StoreSource x.bits), scalarStoreAt? pc = some x ∧ x.op = .move source := by
  simp only [secretInputStorePCs, List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_, _, rfl, rfl⟩

private abbrev copyRange (initial : RamState) :=
  (Component.mem (stackPtr initial - 144) 32).Covers

private abbrev callerRange (e : Edge) :=
  Wrapper.secretKey.writeFootprint (CryptoImage.p256.output e.after)
    (stackPtr e.after).toNat (stackPtr e.after).toNat

/-- Physical step for a move in the caller's chosen raw block trace. The
evaluated PID 1 writes touch only the 32-byte input copy on the callee stack. -/
theorem secret_input_store_step {h e ret state initial input f g n m before start tick r p k}
    (v : EntryView e.after initial) (reached : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : secretOp.valid initial input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (prior : Advances (returnBoundary initial) before initial start)
    (trace : _root_.Crypto.StoreTrace (_root_.Crypto.BlockRow.restrict P256.Proofs.SecretKeyWrapper.Copy.runRows
      table.guardedRamWrites?) (returnBoundary initial) start 14 (copyRange initial))
    (index : tick < 14) (here : KeyReach table (callerRange e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after (before+tick) r p k) (site : k.RIP ∈ secretInputStorePCs)
    (pr : ReadyToStep p) (kr : ReadyToStepAt 0 false k) {live} (big : SameFlags live r k)
    (small : SameFlags live p k) (i : StepInputs) :
    ∃ t q u, KeyOwned table (returnBoundary initial) v.watch (callerRange e) r p k i t q u ∧
      ReadyToStep t ∧ ReadyToStep q ∧ ReadyToStepAt 0 false u ∧ SameFlags live t u ∧ SameFlags live q u ∧
      ∀ a, _root_.Crypto.WritesByte (table.evaluatedWrites k i) a → copyRange initial a := by
  obtain ⟨x, value, found, move⟩ := secretMoveAt site
  obtain ⟨position, registered⟩ := scalarStoreAt_registered found
  have wide := trace.of_restrict.mono fun a hit =>
    stackBytesInsideEntry (im := .p256) .secretKey v (stackOfValid .secretKey valid)
      (offset := 144) (bytes := 32) (by decide) (by decide) hit
  obtain ⟨t, q, u, owned, ready, shadowReady, kernel, fullFlags, smallFlags⟩ :=
    ScalarStore.reached .secretKey input (by decide) v reached ep call machine valid fp src prior
      wide index here registered position.symm (live := live) (fun f hf => big f hf.1)
      (fun f hf => small f hf.1) (by simp [ScalarStore.FlagInputEq, move, ScalarStore.flagInput])
      (by simp [ScalarStore.FlagInputEq, move, ScalarStore.flagInput]) (by simp [move, ScalarStore.Live]) pr kr i
  refine ⟨t, q, u, owned, ready, shadowReady, kernel, fullFlags, smallFlags, ?_⟩
  obtain ⟨_, _, _, _, cur⟩ := here.cursor src
  obtain ⟨_, row, lookup, _, _, bound⟩ := here.atBlockSite prior trace index
  rw [cur.fullCPU.rip] at lookup
  obtain ⟨row', measured, checked, _⟩ := registered.row
  cases Option.some.inj (((position ▸ measured) : table.lookup k.RIP.toNat = some row').symm.trans lookup)
  have same := x.effect_eq (s := attemptState k i.bits) cur.fullCPU.regs
    (by simp [ScalarStore.FlagInputEq, move, ScalarStore.flagInput])
    (by simp [move, ScalarStore.rmw])
  have equal : table.evaluatedWrites k i = (row.ramEffect r).writes := by
    simp only [BodyTable.evaluatedWrites, BodyTable.writes_of_lookup lookup, Option.getD_some,
      checked.kernelEffect, checked.bareEffect, same]
  rintro a ⟨w, member, hit⟩
  exact bound w (equal ▸ member) a hit

end ProvableZdr.Gate.CryptoBridge.P256Body
