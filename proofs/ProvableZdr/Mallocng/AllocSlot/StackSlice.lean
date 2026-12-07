import ProvableZdr.Mallocng.AllocSlot.Stack

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (AllInjective NumDisjoint Call Range)
open ProvableZdr.Llama2c.StackWords (slot)

/-- Build an internal stack frame from a writable slice in the current heap state.
The slice may already have survived an earlier anonymous mapping. -/
theorem SlotStack.of_slice {H : HeapState} (c : Call) (win : Range) (inj : AllInjective c.mem)
    (depth : 88≤c.rsp.toNat) (align : c.rsp.toNat % 16=8)
    (read : Readable c.mem win.1 win.2) (write : Writable image.code c.mem win.1 win.2)
    (inside : ∀ i : Fin 7,Within (slot c i,8) win) (ctx : NumDisjoint (ctxAddr,ctxSize) win)
    (rgn : ∀ r∈H.regions,NumDisjoint r.range win) (stat : ∀ f∈rodataFields++globalFields,NumDisjoint f.range win) :
    SlotStack c H := by
  have rd (i : Fin 7) : Readable c.mem (slot c i) 8 := read.sub (inside i).1 (inside i).2
  refine ⟨⟨rd,fun i _ => write.sub (inside i).1 (inside i).2,?_⟩,depth,align,
    fun i _ => NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ (inside i) ctx,
    fun r hr i => NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ (inside i) (rgn r hr),
    fun f hf i _ => NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ (inside i) (stat f hf)⟩
  intro i j ne
  apply inj.apart (rd i).1 (rd j).1
  have which : i.val≠j.val := fun eq => ne (Fin.ext eq)
  have start (k : Fin 7) : (slot c k).toNat=c.rsp.toNat-8*k.val := ProvableZdr.Llama2c.rsp_sub_toNat (by have := k.isLt;omega)
  have := i.isLt
  have := j.isLt
  simp only [NumDisjoint,start];omega

end ProvableZdr.Mallocng.AllocSlot
