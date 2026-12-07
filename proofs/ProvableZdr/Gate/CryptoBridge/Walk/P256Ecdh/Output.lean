import P256.Proofs.EcdhWrapper.Finish.Copy.Memory
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarDestination
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Guards

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.EcdhWrapper.Finish.Copy
attribute [local instance] bodyBindings

/-- Write a word in the 40-byte ECDH result, including a word crossing a page boundary. -/
theorem ecdh_output_word {h e ret state initial args f g n m tick live off}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (x : ScalarStore) (row : x.Registered table) (bits : x.bits = 64) {val : StoreSource x.bits} (move : x.op = .move val)
    (base : EcdhAt v tick x.pc live) (bound : off+8 ≤ 40)
    (addr : ∀ {r p k}, EcdhReach v tick r p k → x.addr r = initial.regValue .rcx + BitVec.ofNat 64 off) :
    EcdhAt v (tick+1) (x.pc+BitVec.ofNat 64 x.length) live := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  have raw := valid.choose_spec
  apply base.advance src
  intro r p k here i
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have ready := base.paired.2 here
  have rd : KeyReady (ScalarStore.Incoming x.op live) r p k :=
    ⟨ready.ram,ready.shadow,ready.kernel,fun f q => ready.flags f q.1,fun f q => ready.shadowFlags f q.1⟩
  have data : DataWritable r (x.addr r) (x.bits/8) := by
    rw [addr here,bits]
    have writable := (output_writable raw (s := r) (fun a => (here.backed a).1)).add off (len := 8) bound
    exact ⟨writable.low,writable.mem,writable.tables⟩
  obtain ⟨t,q,u,owned,next,held,_⟩ := ScalarStore.atDestination key v rc ep call machine valid fp src here row
    (cur.fullCPU.rip.symm.trans (base.rip here)) rd
    (by simp [ScalarStore.FlagInputEq,move,ScalarStore.flagInput])
    (by simp [ScalarStore.FlagInputEq,move,ScalarStore.flagInput]) (by simp [move,ScalarStore.Live]) data
    (fun a hit => by
      rw [addr here,bits] at hit
      have h := output_contains raw bound hit
      change (initial.regValue .rcx).toNat ≤ a.toNat ∧ a.toNat < (initial.regValue .rcx).toNat + 40 at h
      have size := capacity raw
      apply Or.inl
      change (e.after.regValue .rcx).toNat ≤ a.toNat ∧ a.toNat < (e.after.regValue .rcx).toNat + (e.after.regValue .r8).toNat
      rw [← v.registers .rcx,← v.registers .r8]
      omega) i
  exact ⟨t,q,u,owned,next,held.rip⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
