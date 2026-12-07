import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.FieldSelectCopy
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRanges
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRestores
import ProvableZdr.Gate.CryptoBridge.Walk.FieldOutputs
import P256.Proofs.Projective.Multiply.Machine.Lookup.Select.Finish.Epilogue
import P256.Proofs.Program.ScalarFrame.Output

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field P256.Proofs.Projective.Multiply.Machine.Lookup.Select
attribute [local instance] bodyBindings

theorem fieldSelectFinish {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m tick s t take count}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) tick initial s)
    (pre : BinaryFieldPre s (returnBoundary initial) 0x114380 128)
    (stack : ∀ a, (Stack.region s 128).Contains a → p256Owned w e a)
    (output : ∀ a, (registerRegion s .rdi 32).Contains a → p256Owned w e a)
    (ran : Advances (returnBoundary initial) count s t) (st : ReturnedState s t take)
    (base : P256At image v (tick+count) 0x1143bf (fun _ => False)) :
    ∃ u, Advances (returnBoundary initial) (count+12) s u ∧ CalleeResult s u (returnBoundary initial) 32 128 ∧
      (∀ i < 32, u.external[s.regValue .rdi + BitVec.ofNat 64 i]? = outputBytes s take i) ∧
      P256At image v (tick+(count+12)) (returnBoundary s).rip (fun _ => False) := by
  let key := p256Key image
  obtain ⟨a,nine,rd,_,held,_⟩ := multiplyLookupTrace (returnBoundary initial) pre.outerBoundary t
    (readyToStep st.machine st.bindingsSupported)
    (programText_slice (programLoaded_codeIn st.loaded) 0x143bf finishCopyBytes (by decide) rfl) (finish_copy_pre pre st)
  obtain ⟨p,z,u,one,sp1,two,sp2,word,three,result,bytes⟩ := finish_return_exact pre st held rd (ran.trans nine)
  have slot : registerRegion t .rsp 32 = MemoryRegion.mk (scratch s).toNat 32 := by
    change MemoryRegion.mk (stackPtr t).toNat 32 = _
    rw [st.rsp]
  have bounded : (MemoryRegion.mk (scratch s).toNat 32).Bounded :=
    stack_buffer_bounded pre.stack (offset := 40) (by decide) (by decide)
  have within (a : Nat) (hit : (MemoryRegion.mk (scratch s).toNat 32).Contains a) :=
    stack a (stack_buffer_contains pre.stack (offset := 40) (by decide) (by decide) hit)
  have cover := ownedRegisterCovers w v rc ep call fp src (child := t) (reg := .rsp) (bytes := 32)
    (by rwa [slot]) (fun a hit => within a (slot ▸ hit))
  have copied := FieldCopy.run image v rc ep call machine valid fp src entered (Nat.le_add_right _ _)
    (scratch s) (s.regValue .rdi) bounded (fun a hit => pre.stack.2.1 a
      (stack_buffer_contains pre.stack (offset := 40) (by decide) (by decide) hit))
    (slot ▸ cover) (ScalarFrame.output_writable pre.toCalleePre (by decide) (fun _ h => h))
    (fun i hi => output _ (finish_output_contains pre hi))
    (forWrapper image (fun tbl => FieldCopy tbl 4 3 8 0x1143bf 0x1143e1) selectOutputCopy) base (by
      intro r q k here
      cases Option.some.inj (here.rawAdvances.1.symm.trans (entered.trans ran))
      exact ⟨st.rsp,st.rbx⟩)
  have moved : P256At image v (tick+count+9) 0x1143e4 (fun _ => False) := copied.step key v rc ep call machine valid fp src
    (action := .keep) (forWrapper image (fun tbl => RegisterEffect.Registered tbl _ _ _) (by check_register_row)) (fun _ hf => hf)
  have pop : P256At image v (tick+count+10) 0x1143e8 (fun _ => False) := moved.step key v rc ep call machine valid fp src
    (action := .write (fun _ => False)) (forWrapper image (fun tbl => RegisterEffect.Registered tbl _ _ _) (by check_register_row))
    (fun _ hf => hf)
  have toCopy := (entered.trans ran).trans nine
  have popped := RegisterEffect.AtPC.popWithin key v rc ep call machine valid fp src entered (by omega) pre.stack stack pop (depth := 0)
    (forWrapper image (fun tbl => StackPop.Registered tbl 0x1143e8 1 3) (StackRow.register rfl rfl rfl))
    (fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans (toCopy.trans one)); exact sp1) (by decide)
  have returned := RegisterEffect.AtPC.returnWithin key v rc ep call machine valid fp src entered (by omega) pre.stack stack
    popped.1 (target := (returnBoundary s).rip) (depth := 0)
    (forWrapper image (fun tbl => ∃ row, tbl.lookup 0x1143e9 = some row ∧ row.bytes = [0xc3]) ⟨_,rfl,rfl⟩)
    (fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans (toCopy.trans two)); exact ⟨by simpa using sp2,word⟩)
    (by decide) (inProgram_low pre.returnInProgram)
  exact ⟨u,ran.trans (nine.trans three),result,bytes,by simpa only [Nat.add_assoc] using returned⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
