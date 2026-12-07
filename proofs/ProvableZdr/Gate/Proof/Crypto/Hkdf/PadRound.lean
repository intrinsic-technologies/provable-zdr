import ProvableZdr.Gate.Proof.Crypto.Hkdf.PadByte

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Spec.Program Hkdf.Proofs.Common.Pad Hkdf.Proofs.Common.Machine Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

/-- Four distinct read-modify-write destinations and the counted backward
branch of one HMAC pad iteration. The returned state is also the raw
seven-step successor at this particular occurrence of the loop. -/
theorem padRound {w h e ret state initial f g n m tick round s bytes} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state) (call : CryptoCall (operation w).2.image e ret)
    (machine : MachineReady initial) (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (variant : Variant) (rows : PadRows (keyBodyTable w key) variant)
    (path : Advances (returnBoundary initial) tick initial s) (ready : ReadyToStep s) (loaded : ProgramLoaded s)
    (outside : ¬ InProgram (returnBoundary initial).rip) (pos : Position variant s round 0 bytes) (inLoop : round < 16)
    (within : ∀ a, (Component.mem (buffer variant s) 64).Covers a → frame w e a.toNat)
    (base : PairedPrefix (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      tick GuardOp.live) :
    ∃ t, Advances (returnBoundary initial) 7 s t ∧ ReadyToStep t ∧ ProgramLoaded t ∧
      AgreesExcept (footprint variant s) s t ∧ t.RIP = (if round+1 < 16 then variant.entry else variant.exit) ∧
      (round+1 < 16 → Position variant t (round+1) 0 bytes) ∧
      PairedPrefix (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
        (tick+7) GuardOp.live := by
  let checked := PairedPrefix (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
  have stores (idx : Nat) (hi : idx ≤ 4) : ∃ t, Advances (returnBoundary initial) idx s t ∧ ReadyToStep t ∧ ProgramLoaded t ∧
      Position variant t round idx bytes ∧ AgreesExcept (footprint variant s) s t ∧ checked (tick+idx) GuardOp.live := by
    induction idx with
    | zero => exact ⟨s,(advances_zero _ _ _).mpr rfl,ready,loaded,pos,.refl _ _,base⟩
    | succ idx ih =>
      have byte : idx < 4 := by omega
      obtain ⟨t,elapsed,rd,text,state,frameT,prev⟩ := ih (by omega)
      obtain ⟨next,run,rd',text',state',frame'⟩ := xor_step rd text outside state inLoop byte
      have nextPair := padByte key v dep ep call machine valid fp src variant rows (path.trans elapsed) state inLoop byte
        (fun a hit => within a (buffer_of_agrees frameT ▸ hit)) prev
      exact ⟨next,elapsed.trans run,rd',text',state',footprint_trans frameT frame',nextPair⟩
  obtain ⟨u,first,rd,text,stateU,frameU,pairU⟩ := stores 4 (by decide)
  obtain ⟨t,last,rdT,textT,ip,cnt,ctrl⟩ := advance_of_layout rd text outside stateU.rip stateU.counter inLoop
  have atCount : RegisterEffect.AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (tick+4) (address variant 4) GuardOp.live := by
    refine ⟨pairU,?_⟩
    intro r p k here
    cases Option.some.inj (here.rawAdvances.1.symm.trans (path.trans first))
    exact stateU.rip
  have atBranch := rows.count.run key v dep ep call machine valid fp src atCount
  have frameT : AgreesExcept (footprint variant u) u t := ctrl.mono (by simp [footprint])
  refine ⟨t,first.trans last,rdT,textT,footprint_trans frameU frameT,ip,?_,?_⟩
  · intro more
    have mem := stateU.toMemory.after frameT
    refine ⟨mem,by simpa [more,address] using ip,cnt,?_⟩
    rw [buffer_of_agrees frameT]
    have saved := stateU.stored.of_agrees ctrl (by simp [Component.Covers])
    simpa only [Nat.mul_succ,Nat.add_zero] using saved
  · apply PairedPrefix.extend src atBranch.paired (by omega)
    intro j r p k here lo hi ready i
    obtain rfl : j = tick+4+2 := by omega
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    exact GuardOp.reached key v dep ep call machine valid fp src here rows.branch
      (cur.fullCPU.rip.symm.trans (atBranch.rip here)) ready i

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
