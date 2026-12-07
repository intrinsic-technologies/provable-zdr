import ProvableZdr.Mallocng.MemOps

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (NumDisjoint AllInjective KeptBytes)

def storeFields (m : KernelData) : List Field → KernelData
  | [] => m
  | f::rest => storeFields (memStore m f.addr (f.value.setWidth (8*f.width))) rest

theorem storeFields_kept (m : KernelData) (fields : List Field) :
    KeptBytes m (storeFields m fields) (fields.map Field.range) := by
  induction fields generalizing m with
  | nil => exact .refl _ _
  | cons f fs ih =>
    have put := KeptBytes.store m f.addr (f.value.setWidth (8*f.width))
    simpa only [storeFields,List.map_cons,Field.range,List.singleton_append,Nat.mul_div_cancel_left _ (by decide : 0<8)] using put.trans (ih _)

theorem storeFields_hold {m : KernelData} {fields : List Field} (code : X86.UserProcess.CodeMap) (inj : AllInjective m)
    (access : ∀ f∈fields, f.width≤16 ∧ Readable m f.addr f.width ∧ Writable code m f.addr f.width)
    (apart : fields.Pairwise fun f g => NumDisjoint f.range g.range) :
    ∀ f∈fields, Field.Holds (storeFields m fields) f := by
  induction fields generalizing m with
  | nil => simp
  | cons f fs ih =>
    let bits := 8*f.width
    let z := memStore m f.addr (f.value.setWidth bits)
    have width : bits/8=f.width := Nat.mul_div_cancel_left _ (by decide)
    have put := KeptBytes.store m f.addr (f.value.setWidth bits)
    obtain ⟨bound,read,write⟩ := access f List.mem_cons_self
    have tail := storeFields_kept z fs
    obtain ⟨separate,pair⟩ := List.pairwise_cons.mp apart
    intro a ha;rcases List.mem_cons.mp ha with rfl|rest
    · refine ⟨tail.readable (put.readable read),?_⟩
      change memLoad (storeFields z fs) a.addr bits=_
      apply Eq.trans (tail.load_disj (n:=bits) (inj.of_space put.space) (by rw [width];exact read.1) ?_)
      · exact memLoad_memStore_kernel code m _ (by unfold bits;omega) (by unfold bits;omega) _ (width ▸ write)
      · intro w hw;obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
        exact ⟨(access x (List.mem_cons_of_mem _ hx)).2.1.1,by rw [width];exact separate x hx⟩
    · apply ih (inj.of_space put.space) _ pair a rest
      intro x hx;obtain ⟨b,rd,wr⟩ := access x (List.mem_cons_of_mem _ hx)
      exact ⟨b,put.readable rd,put.writable wr⟩

end ProvableZdr.Mallocng.Malloc.Public
