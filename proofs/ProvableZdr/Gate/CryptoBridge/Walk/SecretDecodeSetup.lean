import ProvableZdr.Gate.CryptoBridge.Walk.SecretDecodeRows
import ProvableZdr.Gate.CryptoBridge.Walk.SecretPrefix
import ProvableZdr.Gate.CryptoBridge.Walk.ReadyPrefix

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open P256.Proofs.SecretKeyWrapper
attribute [local instance] bodyBindings

private abbrev inside (e : Edge) := Wrapper.secretKey.writeFootprint (CryptoImage.p256.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

private theorem workInside {e ret initial} (v : EntryView e.after initial) (call : CryptoCall .p256 e ret)
    (stack : Prelude.Stack.Valid initial 560) (a : BitVec 64) (hit : (inlineWorkRegion initial).Contains a.toNat) : inside e a.toNat := by
  change (stackPtr initial).toNat - 560 ≤ a.toNat ∧ a.toNat < (stackPtr initial).toNat - 560 + 512 at hit
  have sp : stackPtr initial = stackPtr e.after := v.registers .rsp
  have caller : (stackPtr e.after).toNat + 8 = (stackPtr e.before).toNat := call.stack
  refine Or.inr (Or.inl ?_)
  change (stackPtr e.after).toNat - 560 ≤ a.toNat ∧ a.toNat < (stackPtr e.after).toNat
  rw [sp] at hit
  have above := (P256.Proofs.Program.stack_bounds stack).1
  rw [sp] at above
  omega

/-- Pair every secret-key row up to the decoder CALL at 0x101ae0. -/
theorem secret_decode_setup {h e ret state initial input}
    (v : EntryView e.after initial) (reached : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (entry : e.after.RIP.toNat = secretOp.entry) (machine : MachineReady initial)
    (valid : secretOp.valid initial input) (obs : secretOp.observed e.after input) (fp : Footprint v .p256) :
    PairedPrefix table (inside e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after 47 GuardOp.live := by
  obtain ⟨_, _, run⟩ := Proof.Crypto.secretKeyFromBytes.1 initial input machine valid
  obtain ⟨_, _, src⟩ := keyCursorAtCall .secretKey input (by decide) v reached ep call machine valid fp run
  obtain ⟨start, _, first, _, _, _, marked⟩ := secret_decoder_at_47 machine valid
  have bounds := marked.of_restrict.mono (workInside v call (stackOfValid .secretKey valid))
  apply PairedPrefix.extend src (first := 37) (secret_prefix v reached ep call entry machine valid obs fp) (by decide)
  intro j r p k here lo hi ready i
  obtain ⟨tick, rfl⟩ := Nat.exists_eq_add_of_le lo
  have index : tick < 10 := by omega
  obtain ⟨_, _, _, _, cur⟩ := here.cursor src
  obtain ⟨site, _⟩ := here.atBlockSite first marked index
  rw [cur.fullCPU.rip] at site
  rcases secret_decoder_cases site with ⟨x, value, found, op⟩ | ⟨op, reg⟩
  · obtain ⟨pc, registered⟩ := scalarStoreAt_registered found
    obtain ⟨t,q,u,owned,ram,small,kernel,flags,shadow⟩ := ScalarStore.reached .secretKey input (by decide)
      v reached ep call machine valid fp src first bounds index here registered pc.symm (live := GuardOp.live)
      (fun f hf => ready.flags f hf.1) (fun f hf => ready.shadowFlags f hf.1)
      (by simp [ScalarStore.FlagInputEq, op, ScalarStore.flagInput]) (by simp [ScalarStore.FlagInputEq, op, ScalarStore.flagInput])
      (by simp [op, ScalarStore.Live]) ready.shadow ready.kernel i
    exact ⟨t,q,u,owned,ram,small,kernel,flags,shadow⟩
  · exact GuardOp.reached (w := .secretKey) (by decide) v reached ep call machine valid fp src here reg rfl ready i

end ProvableZdr.Gate.CryptoBridge.P256Body
