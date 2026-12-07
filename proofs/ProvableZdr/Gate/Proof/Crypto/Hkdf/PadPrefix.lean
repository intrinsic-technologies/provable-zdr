import ProvableZdr.Gate.Proof.Crypto.Hkdf.PadRound

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Spec.Program Hkdf.Proofs.Common.Pad Hkdf.Proofs.Common.Machine Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

/-- Pair all 16 iterations of the HMAC byte pad, including the final
fallthrough. The caller supplies the raw pad precondition at its exact entry. -/
theorem padPrefix {w h e ret state initial f g n m tick s pointer bytes} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state) (call : CryptoCall (operation w).2.image e ret)
    (machine : MachineReady initial) (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (variant : Variant) (rows : PadRows (keyBodyTable w key) variant)
    (path : Advances (returnBoundary initial) tick initial s) (pre : Pre variant (returnBoundary initial) s pointer bytes)
    (within : ∀ a, (Component.mem pointer 64).Covers a → frame w e a.toNat)
    (base : PairedPrefix (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      tick GuardOp.live) :
    RegisterEffect.AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      (tick+112) variant.exit GuardOp.live := by
  let checked := PairedPrefix (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
  let vec : Vector UInt8 64 := ⟨bytes.data,pre.bytes.1⟩
  have rounds (j : Nat) (hj : j ≤ 16) : ∃ t, Advances (returnBoundary initial) (7*j) s t ∧
      ReadyToStep t ∧ ProgramLoaded t ∧ buffer variant t = pointer ∧
      (j < 16 → Position variant t j 0 vec) ∧ (j = 16 → t.RIP = variant.exit) ∧ checked (tick+7*j) GuardOp.live := by
    induction j with
    | zero => exact ⟨s,(advances_zero _ _ _).mpr rfl,supportedMachine_readyToStep pre.machine,pre.loaded,pre.base.symm,
        fun _ => pre.position,by omega,base⟩
    | succ j ih =>
      have more : j < 16 := by omega
      obtain ⟨r,elapsed,rd,text,buf,pos,_,pair⟩ := ih (by omega)
      obtain ⟨t,run,next,loaded,frameT,ip,cont,paired⟩ := padRound key v dep ep call machine valid fp src variant rows
        (path.trans elapsed) rd text pre.outside (pos more) more (fun a hit => within a (buf ▸ hit)) pair
      refine ⟨t,?_,next,loaded,(buffer_of_agrees frameT).trans buf,cont,?_,?_⟩
      · simpa only [Nat.mul_succ] using elapsed.trans run
      · intro endAt; simpa only [endAt,Nat.lt_irrefl,ite_false] using ip
      · simpa only [Nat.mul_succ,Nat.add_assoc] using paired
  obtain ⟨t,elapsed,_,_,_,_,ip,paired⟩ := rounds 16 (by decide)
  refine ⟨paired,?_⟩
  intro r p k here
  cases Option.some.inj (here.rawAdvances.1.symm.trans (path.trans elapsed))
  exact ip rfl

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
