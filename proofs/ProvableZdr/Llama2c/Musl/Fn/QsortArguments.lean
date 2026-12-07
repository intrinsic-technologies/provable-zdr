import ProvableZdr.Llama2c.Musl.Fn.QsortStackStore
import ProvableZdr.Llama2c.Musl.Fn.QsortState
import ProvableZdr.Llama2c.Musl.Fn.TrinkleCall

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

/-- The argument and mask writes fit either below the loop RSP or in its four
volatile words. The persistent size table begins immediately after these words. -/
def argSlot (x : StackStore) :=
  x.offset+x.width/8≤1400 ∨ 1432≤x.offset ∧ x.offset+x.width/8≤1464

theorem stackArgs {c keys L m src} (s : Stack c) (st : ArrayState c keys L m src)
    (xs : List StackStore) (slots : ∀ x ∈ xs, argSlot x) :
    ArrayState c keys L (StackStore.run c xs m) src := by
  have frame := StackStore.frame c xs m
  have within (r : Range) (hr : r ∈ StackStore.ranges c xs) : scratchWrite c r := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    have ok := slots x hx
    unfold argSlot at ok
    have loc := s.offset (by omega : x.offset<2296)
    exact ⟨by dsimp only; omega, by dsimp only; omega⟩
  have empty : ∀ r ∈ StackStore.ranges c xs, pathWrite c [] r := fun r hr => Or.inl (within r hr)
  have whole := rotationFrame s st.vocab (by simp : ∀ j ∈ ([] : List Nat), j<32000) frame empty
  have moves := rotationCopies s st.vocab (AllInjective.of_space st.frame.space s.injective)
    (List.nodup_nil) (by simp) frame empty (by simp)
  have changed := (KeptBytes.refl m (loopWrites c)).absorb frame (by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    have ok := slots x hx
    unfold argSlot at ok
    have loc := s.offset (by omega : x.offset<2296)
    have start : ((header c).sp+32).toNat=(bottom c).toNat+1432 := by
      rw [show (header c).sp+32=stackAt c 1432 from headerAt c 32,s.offset (by decide)]
    have cap := s.write.1
    rcases ok with down | up
    · exact ⟨_,.head _,show (bottom c).toNat ≤ (stackAt c x.offset).toNat by omega,
        show (stackAt c x.offset).toNat+x.width/8 ≤ (bottom c).toNat+1400 by omega, by dsimp only; omega⟩
    · exact ⟨_,.tail _ (.head _),show ((header c).sp+32).toNat ≤ (stackAt c x.offset).toNat by omega,
        show (stackAt c x.offset).toNat+x.width/8 ≤ ((header c).sp+32).toNat+32 by omega,by dsimp only; omega⟩)
  have stable : sourceIndex []=id := funext (fun _ => sourceOutside (by simp))
  have after := st.vocab.afterCopies s whole (fun _ => sourceBound (p:=[]) (by simp)) moves
  simpa only [stable,Function.comp_id] using st.afterRotation s List.nodup_nil (by simp) whole changed moves after

/-- At an untrusted CALL the assembly first stores both mask words, pushes the
size table pointer and pushes trusty=0. Three indirect inputs are then loaded. -/
def repairArgs (c : Call) (mask : Nat) : List StackStore :=
  [⟨1448,64,BitVec.ofNat 64 mask⟩,⟨1456,64,0⟩,⟨1392,64,(header c).sp+64⟩,⟨1384,64,0⟩]

def repairPC (final_ : Bool) : BitVec 64 := if final_ then 0x410845 else 0x41077f
def repairResume (final_ : Bool) := if final_ then 20 else 13

def repairSpills (c : Call) (u : Tree) (final_ : Bool) : List StackStore :=
  [⟨1444,32,BitVec.ofNat 32 u.rank⟩,⟨1432,64,cell (header c).base u.root⟩,⟨1376,64,repairPC final_⟩]

def repairMem (c : Call) (u : Tree) (mask : Nat) (m : KernelData) (final_ : Bool) :=
  StackStore.run c (repairArgs c mask++repairSpills c u final_) m

theorem repairState {c keys L src m} (s : Stack c) (st : ArrayState c keys L m src) (u mask final_) :
    ArrayState c keys L (repairMem c u mask m final_) src := by
  apply stackArgs s st
  simp [repairArgs,repairSpills,argSlot]

end ProvableZdr.Llama2c.Qsort
