import P256.Proofs.EcdhWrapper.Finish.Return.Restore
import ProvableZdr.Gate.CryptoBridge.Walk.FinalReturn
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Input

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.EcdhWrapper
attribute [local instance] bodyBindings

/-- The unique raw execution and the physical prefix through its final RET,
including every intervening peer decision. -/
abbrev EcdhReturned {e : Edge} {initial} (v : EntryView e.after initial) (fuel : Nat) : Prop :=
  ∃ f, UniqueExecution initial fuel f ∧ PairedPrefix table
    (Wrapper.ecdh.writeFootprint (CryptoImage.p256.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
    (returnBoundary initial) v.watch initial (runnerRAM v) e.after fuel GuardOp.live

section
variable {h e ret state initial input f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before)
  (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
  (machine : MachineReady initial) (valid : ecdhOp.valid initial input) (fp : Footprint v .p256)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include v rc ep call machine valid fp src in
/-- Add back the wrapper's frame, restore all six callee-saved registers, and
execute the first outer RET at the caller's measured stack word. -/
theorem ecdh_restore {tick t} (base : EcdhAt v tick 0x106cdc)
    (path : Advances (returnBoundary initial) tick initial t)
    (hbT : MachineRamUnitStrideDecodable bodyBindings t)
    (hmT : SupportedIntegerMachineState bodyBindings.processor t)
    (loaded : ProgramLoaded t) (df : DirectionFlagUnset t)
    (grow : ∀ a : BitVec 64, (initial.external[a]?).isSome → (t.external[a]?).isSome)
    (rsp : stackPtr t = stackPtr initial-504)
    (saved : ∀ reg ∈ savedRegisters,
      memLoad t.external (stackPtr initial-BitVec.ofNat 64 reg.2) 64 = initial.regValue reg.1)
    (word : memLoad t.external (stackPtr initial) 64 = (returnBoundary initial).rip)
    (ip : t.RIP = 0x106cdc) : EcdhReturned v (tick+8) := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  obtain ⟨slices,raw⟩ := valid
  have valid : ecdhOp.valid initial input := ⟨slices,raw⟩
  have hb := initial_boundary raw machine.2 machine.1
  obtain ⟨boundary,he,low,outside⟩ := raw.returnAddress
  rw [hb] at he
  cases he
  obtain ⟨⟨a,one,popPC,popSP⟩,⟨z,seven,retPC,retWord⟩,u,eight,_⟩ :=
    Finish.Return.restore_exact raw.stackAvailable.1 hbT hmT loaded df
      grow rsp saved word ip outside low
  have afterAdd : EcdhAt v (tick+1) 0x106ce3 := base.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  have start : StackPush.Located table _ _ _ _ _ _ (tick+1) GuardOp.live 0x106ce3 48 :=
    ⟨afterAdd.paired,fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans (path.trans one)))
      rw [eq]
      exact ⟨popPC,popSP⟩⟩
  have p1 := HkdfRows.popLocated key v rc ep call machine valid fp src (depth := 40) start
    (pc := 0x106ce3) (len := 1) (dst := 3) (StackRow.register rfl rfl rfl) (by decide)
  have p2 := HkdfRows.popLocated key v rc ep call machine valid fp src (depth := 32) p1
    (pc := 0x106ce4) (len := 2) (dst := 12) (StackRow.register rfl rfl rfl) (by decide)
  have p3 := HkdfRows.popLocated key v rc ep call machine valid fp src (depth := 24) p2
    (pc := 0x106ce6) (len := 2) (dst := 13) (StackRow.register rfl rfl rfl) (by decide)
  have p4 := HkdfRows.popLocated key v rc ep call machine valid fp src (depth := 16) p3
    (pc := 0x106ce8) (len := 2) (dst := 14) (StackRow.register rfl rfl rfl) (by decide)
  have p5 := HkdfRows.popLocated key v rc ep call machine valid fp src (depth := 8) p4
    (pc := 0x106cea) (len := 2) (dst := 15) (StackRow.register rfl rfl rfl) (by decide)
  have p6 := HkdfRows.popLocated key v rc ep call machine valid fp src (depth := 0) p5
    (pc := 0x106cec) (len := 1) (dst := 5) (StackRow.register rfl rfl rfl) (by decide)
  have atRet := path.trans seven
  refine ⟨u,StackReturn.uniqueAtLast hb atRet (path.returns eight),?_⟩
  apply StackReturn.pairedFinalReturn key v rc ep call machine valid fp src p6 ⟨_,rfl,rfl⟩
  intro r p k here
  have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans atRet))
  rwa [eq,retWord]

end
end ProvableZdr.Gate.CryptoBridge.P256Body
