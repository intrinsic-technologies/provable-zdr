import P256.Proofs.SecretKeyWrapper.Epilogue.Restore
import P256.Proofs.SecretKeyWrapper.Epilogue.Branch
import ProvableZdr.Gate.CryptoBridge.Walk.FinalReturn
import ProvableZdr.Gate.CryptoBridge.Walk.ReadBeLimb

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.SecretKeyWrapper
attribute [local instance] bodyBindings

/-- The unique raw execution and the physical prefix through its final RET,
including every intervening peer decision. -/
abbrev SecretReturned {e : Edge} {initial} (v : EntryView e.after initial) (fuel : Nat) : Prop :=
  ∃ f, UniqueExecution initial fuel f ∧ PairedPrefix table
    (Wrapper.secretKey.writeFootprint (CryptoImage.p256.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
    (returnBoundary initial) v.watch initial (runnerRAM v) e.after fuel GuardOp.live

section
variable {h e ret state initial input f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before)
  (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
  (machine : MachineReady initial) (valid : secretOp.valid initial input) (fp : Footprint v .p256)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include v rc ep call machine valid fp src in
/-- Add back the wrapper's frame, restore all six callee-saved registers, and
execute the first outer RET at the caller's measured stack word. -/
theorem secret_restore {tick t} (base : SecretAt v tick 0x101c0d)
    (path : Advances (returnBoundary initial) tick initial t) (st : Epilogue.State initial t)
    (ip : t.RIP = 0x101c0d) : SecretReturned v (tick+8) := by
  have key : (operation .secretKey).2.image ≠ .aesGcm := by decide
  obtain ⟨slices,raw⟩ := valid
  have valid : secretOp.valid initial input := ⟨slices,raw⟩
  have hb := initial_boundary raw machine.2 machine.1
  obtain ⟨boundary,he,low,outside⟩ := raw.returnAddress
  rw [hb] at he
  cases he
  obtain ⟨⟨a,one,popPC,popSP⟩,⟨z,seven,retPC,retWord⟩,u,eight,_⟩ :=
    Epilogue.restore_exact raw.stackAvailable.1 st.bindingsSupported st.machine st.loaded st.directionFlag
      st.allocated st.rsp st.saved st.returnAddress ip outside low
  have afterAdd : SecretAt v (tick+1) 0x101c14 := base.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  have start : StackPush.Located table _ _ _ _ _ _ (tick+1) GuardOp.live 0x101c14 48 :=
    ⟨afterAdd.paired,fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans (path.trans one)))
      rw [eq]
      exact ⟨popPC,popSP⟩⟩
  have p1 := HkdfRows.popLocated key v rc ep call machine valid fp src (depth := 40) start
    (pc := 0x101c14) (len := 1) (dst := 3) (StackRow.register rfl rfl rfl) (by decide)
  have p2 := HkdfRows.popLocated key v rc ep call machine valid fp src (depth := 32) p1
    (pc := 0x101c15) (len := 2) (dst := 12) (StackRow.register rfl rfl rfl) (by decide)
  have p3 := HkdfRows.popLocated key v rc ep call machine valid fp src (depth := 24) p2
    (pc := 0x101c17) (len := 2) (dst := 13) (StackRow.register rfl rfl rfl) (by decide)
  have p4 := HkdfRows.popLocated key v rc ep call machine valid fp src (depth := 16) p3
    (pc := 0x101c19) (len := 2) (dst := 14) (StackRow.register rfl rfl rfl) (by decide)
  have p5 := HkdfRows.popLocated key v rc ep call machine valid fp src (depth := 8) p4
    (pc := 0x101c1b) (len := 2) (dst := 15) (StackRow.register rfl rfl rfl) (by decide)
  have p6 := HkdfRows.popLocated key v rc ep call machine valid fp src (depth := 0) p5
    (pc := 0x101c1d) (len := 1) (dst := 5) (StackRow.register rfl rfl rfl) (by decide)
  have atRet := path.trans seven
  refine ⟨u,StackReturn.uniqueAtLast hb atRet (path.returns eight),?_⟩
  apply StackReturn.pairedFinalReturn key v rc ep call machine valid fp src p6 ⟨_,rfl,rfl⟩
  intro r p k here
  have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans atRet))
  rwa [eq,retWord]

include v rc ep call machine valid fp src in
theorem secret_reject {tick t} (base : SecretAt v tick 0x101c08)
    (path : Advances (returnBoundary initial) tick initial t) (st : Epilogue.State initial t)
    (ip : t.RIP = 0x101c08) : SecretReturned v (tick+9) := by
  have key : (operation .secretKey).2.image ≠ .aesGcm := by decide
  have outside := outer_boundary valid.choose_spec machine.2 machine.1
  obtain ⟨u,one,stateU,pc,_,_⟩ := Epilogue.reject_branch st outside ip
  have afterStatus : SecretAt v (tick+1) 0x101c0d := base.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  exact secret_restore v rc ep call machine valid fp src afterStatus (path.trans one) stateU pc

end
end ProvableZdr.Gate.CryptoBridge.P256Body
