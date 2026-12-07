import P256.Proofs.Sec1.Wrapper.Restore
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Guards
import ProvableZdr.Gate.CryptoBridge.Walk.FinalReturn

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Sec1.Wrapper
attribute [local instance] bodyBindings

/-- The unique raw execution and the physical prefix through its final RET,
including every intervening peer decision. -/
abbrev Sec1Returned {e : Edge} {initial} (v : EntryView e.after initial) (fuel : Nat) : Prop :=
  ∃ f, UniqueExecution initial fuel f ∧ PairedPrefix table
    (Wrapper.sec1.writeFootprint (CryptoImage.p256.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
    (returnBoundary initial) v.watch initial (runnerRAM v) e.after fuel GuardOp.live

section
variable {h e ret state initial input f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before)
  (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
  (machine : MachineReady initial) (valid : sec1Op.valid initial input) (fp : Footprint v .p256)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include v rc ep call machine valid fp src in
/-- Add back the wrapper's frame, restore the three callee-saved registers, and
execute the first outer RET at the caller's measured stack word. -/
theorem sec1_restore {tick t live} (base : Sec1At v tick 0x1018d8 live)
    (path : Advances (returnBoundary initial) tick initial t) (st : ReturnState initial t)
    (ip : t.RIP = 0x1018d8) : Sec1Returned v (tick+5) := by
  have key : (operation .sec1).2.image ≠ .aesGcm := by decide
  obtain ⟨slices,raw⟩ := valid
  have valid : sec1Op.valid initial input := ⟨slices,raw⟩
  have hb := initial_boundary raw machine.2 machine.1
  obtain ⟨boundary,he,low,outside⟩ := raw.returnAddress
  rw [hb] at he
  cases he
  obtain ⟨⟨a,one,popPC,popSP⟩,⟨z,four,retPC,retWord⟩,u,five,_⟩ :=
    restore_exact st raw.stackAvailable.1 outside low ip
  have afterAdd : Sec1At v (tick+1) 0x1018df := base.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  have start : StackPush.Located table _ _ _ _ _ _ (tick+1) GuardOp.live 0x1018df 24 :=
    ⟨afterAdd.paired,fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans (path.trans one)))
      rw [eq]
      exact ⟨popPC,popSP⟩⟩
  have p1 := HkdfRows.popLocated key v rc ep call machine valid fp src (depth := 16) start
    (pc := 0x1018df) (len := 1) (dst := 3) (StackRow.register rfl rfl rfl) (by decide)
  have p2 := HkdfRows.popLocated key v rc ep call machine valid fp src (depth := 8) p1
    (pc := 0x1018e0) (len := 2) (dst := 14) (StackRow.register rfl rfl rfl) (by decide)
  have p3 := HkdfRows.popLocated key v rc ep call machine valid fp src (depth := 0) p2
    (pc := 0x1018e2) (len := 2) (dst := 15) (StackRow.register rfl rfl rfl) (by decide)
  have atRet := path.trans four
  refine ⟨u,StackReturn.uniqueAtLast hb atRet (path.returns five),?_⟩
  apply StackReturn.pairedFinalReturn key v rc ep call machine valid fp src p3 ⟨_,rfl,rfl⟩
  intro r p k here
  have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans atRet))
  rwa [eq,retWord]

end
end ProvableZdr.Gate.CryptoBridge.P256Body
