import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineEquation
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.FieldMultiplyProduct
import ProvableZdr.Gate.CryptoBridge.Walk.FieldReduction
import P256.Proofs.Field.Montgomery.Wrapper.Reduction
import P256.Proofs.Field.Montgomery.Wrapper.Epilogue

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field P256.Proofs.Field.Montgomery P256.Proofs.Field.Montgomery.Wrapper
attribute [local instance] bodyBindings

/-- Reduce the 64-byte product and return from either Montgomery wrapper. -/
theorem reduceProduct (square : Bool) {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m tick s t x y pc}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) tick initial s)
    (pre : CalleePre s (returnBoundary initial) pc 32 32 280)
    (stack : ∀ a, (Stack.region s 280).Contains a → p256Owned w e a)
    (output : ∀ a, (registerRegion s .rdi 32).Contains a → p256Owned w e a)
    (product : Advances (returnBoundary initial) 182 s t) (st : FrameState s t)
    (rip : t.RIP = (if square then 0x11387d else 0x11390d))
    (left : t.regValue .rsi = scratch s) (right : t.regValue .rdx = scratch s+32) (dst : t.regValue .rdi = s.regValue .rdi)
    (bytes : Bytes t.external (scratch s) 64 (fun i => UInt8.ofNat (((x*2^256%p)*(y*2^256%p))/256^i%256)))
    (atCall : P256At image v (tick+182) (if square then 0x11387d else 0x11390d) (fun _ => False)) :
    ∃ final, Advances (returnBoundary initial) 340 s final ∧ CalleeResult s final (returnBoundary initial) 32 280 ∧
      MontgomeryAt final (s.regValue .rdi) (x*y%p) ∧ P256At image v (tick+340) (returnBoundary s).rip (fun _ => False) := by
  let key := p256Key image
  have bound : (x * 2^256 % P256.Spec.Operations.domain.p) * (y * 2^256 % P256.Spec.Operations.domain.p) < p*2^256 :=
    Nat.mul_lt_mul_of_lt_of_lt (Nat.mod_lt _ p_pos) (Nat.lt_trans (Nat.mod_lt _ p_pos) p_lt_radix)
  obtain ⟨⟨child,one,childPre,sp,low,high,outAddr,retWord⟩,z,reduce,stZ,ripZ,value⟩ :=
    reduction_stage_marked square pre st rip left right dst bytes bound
  have pushed := StackPush.pushWithin key v rc ep call machine valid fp src entered pre.stack
    (fun a hit page => pre.avoids _ (by simp) a hit (.inr page)) stack atCall (depth := 136)
    (fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans (entered.trans product)); exact st.rsp)
    (forWrapper image (fun tbl => StackPush.Registered tbl (if square then 0x11387d else 0x11390d) 0x113c10 (.imm (if square then 0x113882 else 0x113912))) (by cases square <;> exact StackPush.register rfl rfl rfl))
    (by omega) (by decide) (by decide)
  have lowWatch := ownedRegisterCovers w v rc ep call fp src childPre.inputBounded (fun a hit =>
    stack a (nestedRegisterRegion pre.stack (offset := 136) low (by decide) (by decide) hit))
  have highWatch := ownedRegisterCovers w v rc ep call fp src childPre.rightBounded (fun a hit =>
    stack a (nestedRegisterRegion pre.stack (offset := 104) high (by decide) (by decide) hit))
  have region : registerRegion child .rdi 32 = registerRegion s .rdi 32 := by unfold registerRegion; rw [outAddr]
  have reduced := FieldWalk.fieldReduction image v rc ep call machine valid fp src ((entered.trans product).trans one)
    childPre lowWatch highWatch (fun a hit => stack a (nestedSubframe pre.stack (depth := 144) sp (by decide) hit))
    (fun a hit => output a (region ▸ hit)) pushed.1
  rw [retWord] at reduced
  obtain ⟨⟨pop,two,sp2⟩,⟨r,three,sp3,word⟩,final,four,result,mem⟩ :=
    finish_return_marked square pre stZ ripZ (product.trans reduce)
  have moved : P256At image v (tick+337) (if square then 0x113885 else 0x113915) (fun _ => False) := reduced.step key v rc ep call machine valid fp src
    (action := .keep) (forWrapper image (fun tbl => RegisterEffect.Registered tbl _ _ _) (by cases square <;> check_register_row)) (fun _ hf => hf)
  have popAt : P256At image v (tick+338) (if square then 0x11388c else 0x11391c) (fun _ => False) := moved.step key v rc ep call machine valid fp src
    (action := .write (fun _ => False)) (forWrapper image (fun tbl => RegisterEffect.Registered tbl _ _ _) (by cases square <;> check_register_row))
    (fun _ hf => hf)
  have toZ := (entered.trans product).trans reduce
  have popped := RegisterEffect.AtPC.popWithin key v rc ep call machine valid fp src entered (by omega) pre.stack stack popAt
    (depth := 0) (forWrapper image (fun tbl => StackPop.Registered tbl (if square then 0x11388c else 0x11391c) 1 3) (by cases square <;> exact StackRow.register rfl rfl rfl))
    (fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans (toZ.trans two)); exact sp2) (by decide)
  have returned := RegisterEffect.AtPC.returnWithin key v rc ep call machine valid fp src entered (by omega) pre.stack stack
    popped.1 (target := (returnBoundary s).rip) (depth := 0)
    (forWrapper image (fun tbl => ∃ row, tbl.lookup (((if square then 0x11388c else 0x11391c : BitVec 64)+1).toNat) = some row ∧ row.bytes = [0xc3]) (by cases square <;> exact ⟨_,rfl,rfl⟩))
    (fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans (toZ.trans three)); exact ⟨by simpa using sp3,word⟩)
    (by decide) (inProgram_low pre.returnInProgram)
  refine ⟨final,(product.trans reduce).trans four,result,montgomeryAt_product ?_,returned⟩
  exact ⟨value.1,fun i hi => by rw [mem]; exact value.2 i hi⟩

/-- The 340-instruction multiply pairs both nested calls and returns the
Montgomery product at the caller's output address. -/
theorem fieldMultiplyRows : FieldMultiplyRows := by
  intro x y w image args h e ret state initial f g n m tick s v key body inside b atRow
  intro rc ep call machine valid fp src entered base start reads contained
  obtain ⟨pre,_,hx,hy⟩ := start
  have stack : ∀ a, (Stack.region s 280).Contains a → p256Owned w e a := fun a hit => contained a (.inr hit)
  have output : ∀ a, (registerRegion s .rdi 32).Contains a → p256Owned w e a := fun a hit => contained a (.inl hit)
  obtain ⟨t,product,st,rip,left,right,dst,bytes,atCall⟩ := fieldMultiplyProduct image v rc ep call machine valid fp src
    entered pre (reads _ (by simp)) (reads _ (by simp)) stack hx.2 hy.2 base
  obtain ⟨final,run,result,value,returned⟩ := reduceProduct false image v rc ep call machine valid fp src entered
    pre.toCalleePre stack output product st rip left right dst bytes atCall
  exact ⟨340,final,run,result,value,returned⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
