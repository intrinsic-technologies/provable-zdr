import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Subtract.Inputs
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Subtract.Core
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineBinary
import P256.Proofs.Ecdh.FieldSubtract.Correct

namespace ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field
attribute [local instance] bodyBindings

/-- A field-subtract execution with the instruction count visible at the return cursor. -/
def FieldSubtractExact (pc : BitVec 64) (length : Nat) : Prop :=
  ∀ (x y : Nat) (w : Wrapper) (image : (operation w).2.image = .p256) (args : (operation w).1)
    {h e ret state initial f g n m tick s} (v : EntryView e.after initial),
    Reached installed h e.before → Endpoint installed h e.before state →
    CryptoCall (operation w).2.image e ret → MachineReady initial → (operation w).2.valid initial args →
    Footprint v (operation w).2.image →
    KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after →
    Advances (returnBoundary initial) tick initial s → P256At image v tick pc (fun _ => False) →
    BinaryFieldPre s (returnBoundary initial) pc 24 →
    MontgomeryAt s (s.regValue .rsi) x → MontgomeryAt s (s.regValue .rdx) y →
    v.Covers (registerRegion s .rsi 32) → v.Covers (registerRegion s .rdx 32) →
    (∀ a, (registerRegion s .rdi 32).Contains a ∨ (Stack.region s 24).Contains a → p256Owned w e a) →
    ∃ t, Advances (returnBoundary initial) length s t ∧ CalleeResult s t (returnBoundary initial) 32 24 ∧
      MontgomeryAt t (s.regValue .rdi) ((x+P256.Spec.Operations.domain.p-y) % P256.Spec.Operations.domain.p) ∧
      P256At image v (tick+length) (returnBoundary s).rip (fun _ => False)

abbrev FieldSubtractRowsAt (pc : BitVec 64) : Prop :=
  Sec1.BinaryFieldRows pc 24 (fun _ => True) (fun x y => (x+P256.Spec.Operations.domain.p-y) % P256.Spec.Operations.domain.p)

theorem FieldSubtractExact.rows {pc length} (run : FieldSubtractExact pc length) : FieldSubtractRowsAt pc := by
  intro x y w image args h e ret state initial f g n m tick s v key body inside b atRow
  intro rc ep call machine valid fp src path base start reads contained
  obtain ⟨pre,_,left,right⟩ := start
  obtain ⟨t,steps,result,value,arrived⟩ := run x y w image args v rc ep call machine valid fp src
    path base pre left right (reads _ (by simp)) (reads _ (by simp)) contained
  exact ⟨length,t,steps,result,value,arrived⟩

/-- The subtraction body makes 94 owned steps, including both restores and the nested RET. -/
theorem fieldSubtractBodyRowsExact : FieldSubtractExact 0x113f20 94 := by
  intro x y w image args h e ret state initial f g n m tick s v
  intro rc ep call machine valid fp src path base pre left right leftRead rightRead contained
  let key := p256Key image
  have stack : ∀ a, (Stack.region s 24).Contains a → p256Owned w e a :=
    fun a hit => contained a (.inr hit)
  obtain ⟨carry,orig⟩ := fieldSubtractInputs image v rc ep call machine valid fp src path pre stack leftRead rightRead base
  obtain ⟨stored,_⟩ := subBlock image v rc ep call machine valid fp src path pre contained fieldSubtractCore
    (by omega) carry orig
  have pop : P256At image v (tick+91) 0x114050 (fun _ => False) :=
    stored.step key v rc ep call machine valid fp src
      (forWrapper image (fun b => RegisterEffect.Registered b 0x11404c 0x114050 (.write (fun _ => False)))
        (by check_register_row)) (fun _ hf => hf)
  obtain ⟨final,result,value,run,a,z,popRun,popSP,retRun,retSP,word⟩ := field_subtract_body_correct_timed pre left right
  have rbx := RegisterEffect.AtPC.popWithin key v rc ep call machine valid fp src path (by omega) pre.stack stack pop (depth := 8)
    (forWrapper image (fun b => StackPop.Registered b 0x114050 1 3) (StackRow.register rfl rfl rfl))
    (fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans (path.trans popRun)))
      rwa [eq]) (by decide)
  have r14 := RegisterEffect.AtPC.popWithin key v rc ep call machine valid fp src path (by omega) pre.stack stack rbx.1 (depth := 0)
    (forWrapper image (fun b => StackPop.Registered b 0x114051 2 14) (StackRow.register rfl rfl rfl)) rbx.2 (by decide)
  refine ⟨final,run,result,value,?_⟩
  apply RegisterEffect.AtPC.returnWithin key v rc ep call machine valid fp src path (by omega) pre.stack stack r14.1 (depth := 0)
    (forWrapper image (fun b => ∃ row, b.lookup 0x114053 = some row ∧ row.bytes = [0xc3]) ⟨_,rfl,rfl⟩)
    _ (by decide) (inProgram_low pre.returnInProgram)
  intro r p k here
  have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans (path.trans retRun)))
  rw [eq]
  exact ⟨by simpa using retSP,word⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
