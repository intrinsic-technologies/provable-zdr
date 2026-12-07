import ProvableZdr.Gate.CryptoBridge.Walk.FieldAdditionCore
import ProvableZdr.Gate.CryptoBridge.Walk.P256Nested

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field
attribute [local instance] bodyBindings

/-- A field-add execution with the instruction count visible at the return cursor. -/
def FieldAdditionExact (pc : BitVec 64) (length : Nat) : Prop :=
  ∀ (x y : Nat) (w : Wrapper) (image : (operation w).2.image = .p256) (args : (operation w).1)
    {h e ret state initial f g n m tick s} (v : EntryView e.after initial),
    Reached installed h e.before → Endpoint installed h e.before state →
    CryptoCall (operation w).2.image e ret → MachineReady initial → (operation w).2.valid initial args →
    Footprint v (operation w).2.image →
    KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after →
    Advances (returnBoundary initial) tick initial s → P256At image v tick pc (fun _ => False) →
    BinaryFieldPre s (returnBoundary initial) pc 16 →
    MontgomeryAt s (s.regValue .rsi) x → MontgomeryAt s (s.regValue .rdx) y →
    v.Covers (registerRegion s .rsi 32) → v.Covers (registerRegion s .rdx 32) →
    (∀ a, (registerRegion s .rdi 32).Contains a ∨ (Stack.region s 16).Contains a → p256Owned w e a) →
    ∃ t, Advances (returnBoundary initial) length s t ∧ CalleeResult s t (returnBoundary initial) 32 16 ∧
      MontgomeryAt t (s.regValue .rdi) ((x+y) % P256.Spec.Operations.domain.p) ∧
      P256At image v (tick+length) (returnBoundary s).rip (fun _ => False)

abbrev FieldAdditionRowsAt (pc : BitVec 64) : Prop :=
  ∀ x y : Nat, NestedRows pc 32 16 (fun s => [registerRegion s .rsi 32, registerRegion s .rdx 32])
    (fun s b => BinaryFieldPre s b pc 16 ∧ True ∧
      MontgomeryAt s (s.regValue .rsi) x ∧ MontgomeryAt s (s.regValue .rdx) y)
    (fun s t => MontgomeryAt t (s.regValue .rdi) ((x+y) % P256.Spec.Operations.domain.p))

theorem FieldAdditionExact.rows {pc length} (run : FieldAdditionExact pc length) : FieldAdditionRowsAt pc := by
  intro x y w image args h e ret state initial f g n m tick s v key body inside b atRow
  intro rc ep call machine valid fp src path base start reads contained
  obtain ⟨pre,_,left,right⟩ := start
  obtain ⟨t,steps,result,value,arrived⟩ := run x y w image args v rc ep call machine valid fp src
    path base pre left right (reads _ (by simp)) (reads _ (by simp)) contained
  exact ⟨length,t,steps,result,value,arrived⟩

/-- Both field addition and doubling enter this 77-instruction body. RSI
and RDX may designate the same field element. -/
theorem fieldAdditionBodyRowsExact : FieldAdditionExact 0x113e10 77 := by
  intro x y w image args h e ret state initial f g n m tick s v
  intro rc ep call machine valid fp src path base pre left right leftRead rightRead contained
  let key := p256Key image
  have stack : ∀ a, (Stack.region s 16).Contains a → p256Owned w e a :=
    fun a hit => contained a (.inr hit)
  obtain ⟨u,t,entry,eight,held,summed⟩ :=
    fieldAddSum image v rc ep call machine valid fp src path pre
      leftRead rightRead base stack
  have addresses : AddAddresses image v s (tick+10) := by
    constructor
    intro r p k here
    have pathToSum := (path.trans entry.execution).trans eight
    have eq : r = t := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans pathToSum))
    subst r
    have frameSP : stackPtr t = stackPtr u :=
      held.agrees.read (n := 64) (r := 4) (by simp [Add.sumEffect, Effect.components])
    have frameOut : t.regValue .rdi = u.regValue .rdi :=
      held.agrees.read (n := 64) (r := 7) (by simp [Add.sumEffect, Effect.components])
    have saved : u.regValue .rdi = s.regValue .rdi :=
      entry.agrees.read (n := 64) (r := 7) (by simp [Add.prologueComponents])
    exact ⟨frameSP.trans entry.rsp,frameOut.trans saved⟩
  have carry : P256At image v (tick+10) 0x113e30 fieldCarry := by
    refine ⟨⟨summed.paired.1,?_⟩,summed.rip⟩
    intro r p k here
    have rd := summed.paired.2 here
    exact ⟨rd.ram,rd.shadow,rd.kernel,fun flag _ => rd.flags flag trivial,
      fun flag _ => rd.shadowFlags flag trivial⟩
  obtain ⟨endCore,_⟩ := fieldAdditionCore.run image v rc ep call machine valid fp src
    path pre contained (by omega) carry addresses
  have pop : P256At image v (tick+75) 0x113f19 (fun _ => False) :=
    endCore.step key v rc ep call machine valid fp src
      (forWrapper image (fun body => RegisterEffect.Registered body 0x113f15 0x113f19 (.write (fun _ => False)))
        (by check_register_row)) (fun _ hf => hf)
  obtain ⟨final,result,value,run,a,z,popRun,popSP,retRun,_,retSP,word⟩ :=
    field_add_body_correct_exact pre left right
  have popped := RegisterEffect.AtPC.popWithin key v rc ep call machine valid fp src path
    (by omega) pre.stack stack pop (depth := 0)
    (forWrapper image (fun body => StackPop.Registered body 0x113f19 1 3) (StackRow.register rfl rfl rfl))
    (fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans (path.trans popRun)))
      rwa [eq]) (by decide)
  refine ⟨final,run,result,value,?_⟩
  apply RegisterEffect.AtPC.returnWithin key v rc ep call machine valid fp src path
    (by omega) pre.stack stack popped.1 (depth := 0)
    (forWrapper image (fun body => ∃ row, body.lookup 0x113f1a = some row ∧ row.bytes = [0xc3]) ⟨_,rfl,rfl⟩)
    _ (by decide) (inProgram_low pre.returnInProgram)
  intro r p k here
  have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans (path.trans retRun)))
  rw [eq]
  exact ⟨by simpa using retSP, word⟩

theorem fieldAdditionBodyRows : FieldAdditionRowsAt 0x113e10 := fieldAdditionBodyRowsExact.rows

end ProvableZdr.Gate.CryptoBridge.P256Body
