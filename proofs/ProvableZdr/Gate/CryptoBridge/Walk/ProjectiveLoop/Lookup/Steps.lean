import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Lookup.Registers
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Lookup.SignBlocks
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Lookup.SignCalls
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Copies
import ProvableZdr.Gate.CryptoBridge.Walk.NestedChoice

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.LookupWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Proofs.Program P256.Proofs.Field P256.Proofs.Projective.Multiply.Machine.Lookup
open Scanning Finishing
attribute [local instance] bodyBindings

private theorem afterCall (off : Nat) : Extracted.textAddress+BitVec.ofNat 64 off+5 =
    Extracted.textAddress+BitVec.ofNat 64 (off+5) := by
  rw [BitVec.ofNat_add,BitVec.add_assoc]
  rfl

private theorem afterCopy (off : Nat) : Extracted.textAddress+BitVec.ofNat 64 off+3 =
    Extracted.textAddress+BitVec.ofNat 64 (off+3) := by
  rw [BitVec.ofNat_add,BitVec.add_assoc]
  rfl

section
variable {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m first s} (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s)
    (pre : CalleePre s (returnBoundary initial) 0x1044a0 768 96 496)
    (inside : ∀ a, (Stack.region s 496).Contains a → p256Owned w e a)
    (covered : v.Covers (registerRegion s .rsi 768))


include rc ep call machine valid fp src entered pre inside covered in
theorem scanSteps : ScanSteps s s (returnBoundary initial) (fun n off => atRow image v (first+n) off) where
  registers := by
    intro tick off count stop legal base
    simpa only [Nat.add_assoc] using registers image v rc ep call machine valid fp src legal base
  choice := by
    intro tick off t site path frame marks base
    have row : StackPush.Registered table (Extracted.textAddress+BitVec.ofNat 64 off) 0x119070
        (.imm (Extracted.textAddress+BitVec.ofNat 64 off+5)) := by
      simp only [choiceSites,List.mem_cons,List.not_mem_nil,or_false] at site
      rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact StackPush.register rfl rfl rfl
    have low : (Extracted.textAddress+BitVec.ofNat 64 off+5).toNat < 2^32 := by
      simp only [choiceSites,List.mem_cons,List.not_mem_nil,or_false] at site
      rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have p := nestedChoice (depth := 360) image v rc ep call machine valid fp src entered (by omega)
      (entered.trans path) pre inside frame.rsp (by decide) (by decide) low row marks base
    rw [afterCall] at p
    simpa only [atRow,Nat.add_assoc] using p
  select := selectExternal image v rc ep call machine valid fp src entered pre inside covered
  copy := by
    intro tick off t site path ip ready si di base
    have measured : CopyRepeat.CopyRepeatRow table .words (Extracted.textAddress+BitVec.ofNat 64 off) ∧
        off+3 < 118431 := by
      simp only [Scanning.copySites,List.mem_cons,List.not_mem_nil,or_false] at site
      rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact ⟨⟨_,rfl,rfl,rfl,rfl⟩,by decide⟩
    have p := copyPointAt image v rc ep call machine valid fp src (entered.trans path) pre.outerBoundary
      measured.1 measured.2 ip base ready
      (by rw [si]; exact stackWatched v rc ep call fp src pre.stack inside (by decide) (by decide))
      (by intro j hj; rw [di]; exact inside _ (ScalarFrame.stack_contains pre (by decide) (by decide) ⟨j,hj,rfl⟩))
    rw [afterCopy] at p
    simpa only [atRow,Nat.add_assoc] using p

include rc ep call machine valid fp src entered pre inside covered in
theorem signSteps (dest : ∀ a, (registerRegion s .rdi 96).Contains a → p256Owned w e a) :
    SignSteps s s (returnBoundary initial) (fun n off => atRow image v (first+n) off) where
  toScanSteps := scanSteps image v rc ep call machine valid fp src entered pre inside covered
  frame := by
    intro tick off count stop t legal path frame base
    have p := calleeBlock image v rc ep call machine valid fp src entered pre inside
      (by decide) (by decide) (by omega) (entered.trans path) frame (signBlock legal) base
    simpa only [Nat.add_assoc] using p
  selectStack := selectStack image v rc ep call machine valid fp src entered pre inside
  negate := by
    intro tick t c x path frame base one retEq sp si di child input
    have p := pushAt image v rc ep call machine valid fp src entered pre inside path frame
      (off := 0x487c) (target := 0x1137d0) (StackPush.register rfl rfl rfl) base
    obtain ⟨n,u,run,result,value,arrived⟩ := negateRows x w image args v rc ep call machine valid fp src
      ((entered.trans path).trans one) p ⟨child,input⟩ (by
        intro region mem
        simp only [List.mem_singleton] at mem
        subst region
        exact ownedRegisterCovers w v rc ep call fp src child.inputBounded (fun a hit =>
          inside a (nestedRegisterRegion pre.stack si (by decide) (by decide) hit))) (fun a hit => inside a (by
          rcases hit with out | stack
          · exact nestedRegisterRegion pre.stack di (by decide) (by decide) out
          · exact nestedSubframe pre.stack sp (by decide) stack))
    rw [retEq,show (0x104881 : BitVec 64) = Extracted.textAddress+BitVec.ofNat 64 0x4881 from by decide] at arrived
    exact ⟨n,u,run,result,value,by simpa only [atRow,Nat.add_assoc] using arrived⟩
  copyBack := by
    intro tick t path ip ready si di base
    have p := copyPointAt image v rc ep call machine valid fp src (entered.trans path) pre.outerBoundary
      (off := 0x4948) ⟨_,rfl,rfl,rfl,rfl⟩ (by decide) ip base ready
      (by rw [si]; exact stackWatched v rc ep call fp src pre.stack inside (by decide) (by decide))
      (by intro j hj; rw [di]; exact inside _ (ScalarFrame.stack_contains pre (by decide) (by decide) ⟨j,hj,rfl⟩))
    rw [afterCopy] at p
    simpa only [atRow,Nat.add_assoc,Nat.reduceAdd] using p
  output := by
    intro tick t path ip ready si di base
    have p := copyPointAt image v rc ep call machine valid fp src (entered.trans path) pre.outerBoundary
      (off := 0x495b) ⟨_,rfl,rfl,rfl,rfl⟩ (by decide) ip base ready
      (by rw [si]; exact stackWatched v rc ep call fp src pre.stack inside (by decide) (by decide))
      (by intro j hj; rw [di]; exact dest _ (memoryRegion_contains_add pre.outputBounded (Nat.le_refl _) (Nat.le_refl _) hj))
    rw [afterCopy] at p
    simpa only [atRow,Nat.add_assoc,Nat.reduceAdd] using p

end
end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.LookupWalk
