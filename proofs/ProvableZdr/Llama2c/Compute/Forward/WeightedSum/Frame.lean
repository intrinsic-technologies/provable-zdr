import ProvableZdr.Llama2c.Compute.Forward.WeightedSum.Clear

namespace ProvableZdr.Llama2c.Compute.Forward.WeightedSum.Clear
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- The pushed return word is below the caller and the head output is in a
    different buffer. This gives the disjointness needed to reload stack fields. -/
private theorem belowOrOutput {m : KernelData} {sp dst : BitVec 64}
    (stack : Readable m sp 64) (out : dst.toNat+512≤Memory.userLimit) (bottom : 8≤sp.toNat)
    (separate : NumDisjoint (sp,64) (dst,512))
    {off size} (fit : Fits off size 64) :
    ∀ r ∈ [(sp-8,8),(dst,512)], r.1.toNat+r.2≤Memory.userLimit ∧
      NumDisjoint (sp+BitVec.ofNat 64 off,size) r := by
  have low := stack.1
  have pos := fit.positive
  have end_ := fit.ending
  have addr := toNat_add_ofNat low (by omega : off<64)
  have ret : (sp-8).toNat=sp.toNat-8 := rsp_sub_toNat bottom
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl
  · exact ⟨by change (sp-8).toNat+8≤Memory.userLimit; omega,
      Or.inr (by change (sp-8).toNat+8≤(sp+BitVec.ofNat 64 off).toNat; omega)⟩
  · refine ⟨out,?_⟩
    change sp.toNat+64≤dst.toNat ∨ dst.toNat+512≤sp.toNat at separate
    change (sp+BitVec.ofNat 64 off).toNat+size≤dst.toNat ∨ dst.toNat+512≤(sp+BitVec.ofNat 64 off).toNat
    omega

theorem load {cm π m n sp off bits} (s : Space cm π m sp) (bottom : 8≤sp.toNat)
    (separate : NumDisjoint (sp,64) (output m sp,512))
    (f : KeptBytes m n (writes sp (output m sp))) (fit : Fits off (bits/8) 64)
    (unstored : off+bits/8≤8 ∨ (16≤off ∧ off+bits/8≤24) ∨ 32≤off) :
    memLoad n (sp+BitVec.ofNat 64 off) bits=memLoad m (sp+BitVec.ofNat 64 off) bits := by
  apply f.load_disj s.injective (fit.read s.stack).1
  intro r hr
  change r ∈ (sp+8,8)::(sp+24,8)::[(sp-8,8),(output m sp,512)] at hr
  have low := s.stack.1
  have valid := fit.ending
  have pos := fit.positive
  have addr := toNat_add_ofNat low (show off<64 by omega)
  rcases List.mem_cons.mp hr with rfl|hr
  · have at8 : (sp+8).toNat=sp.toNat+8 := toNat_add_ofNat low (by decide : 8<64)
    refine ⟨s.scratch8.1,?_⟩
    change (sp+BitVec.ofNat 64 off).toNat+bits/8≤(sp+8).toNat ∨ (sp+8).toNat+8≤(sp+BitVec.ofNat 64 off).toNat
    omega
  rcases List.mem_cons.mp hr with rfl|hr
  · have at24 : (sp+24).toNat=sp.toNat+24 := toNat_add_ofNat low (by decide : 24<64)
    refine ⟨s.scratch24.1,?_⟩
    change (sp+BitVec.ofNat 64 off).toNat+bits/8≤(sp+24).toNat ∨ (sp+24).toNat+8≤(sp+BitVec.ofNat 64 off).toNat
    omega
  exact belowOrOutput s.stack s.writable.1 bottom separate fit r hr

theorem saved {cm π m n} {v : Regs} (s : Space cm π m (word v 4)) (bottom : 8≤(word v 4).toNat)
    (separate : NumDisjoint (word v 4,64) (output m (word v 4),512))
    (f : KeptBytes (spilled v m) n [(word v 4-8,8),(output m (word v 4),512)]) :
    memLoad n (word v 4+8) 64=word v 9 ∧ memLoad n (word v 4+24) 64=headBase m (word v 4) := by
  let sp := word v 4
  let k := memStore m (sp+8) (word v 9)
  have f1 : KeptBytes m k [(sp+8,8)] := KeptBytes.store ..
  have f2 : KeptBytes k (spilled v m) [(sp+24,8)] := KeptBytes.store ..
  have inj := s.injective.of_space (f1.trans f2).space
  have latest (off : Nat) (fit : Fits off 8 64) :
      memLoad n (sp+BitVec.ofNat 64 off) 64=memLoad (spilled v m) (sp+BitVec.ofNat 64 off) 64 := by
    exact f.load_disj inj (fit.read s.stack).1 (belowOrOutput s.stack s.writable.1 bottom separate fit)
  have at8 : (sp+8).toNat=sp.toNat+8 := toNat_add_ofNat s.stack.1 (by decide : 8<64)
  have at24 : (sp+24).toNat=sp.toNat+24 := toNat_add_ofNat s.stack.1 (by decide : 24<64)
  have unchanged : memLoad (spilled v m) (sp+8) 64=memLoad k (sp+8) 64 := by
    apply f2.load_disj (s.injective.of_space f1.space) s.scratch8.1
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨s.scratch24.1,Or.inl (by change (sp+8).toNat+8≤(sp+24).toNat; omega)⟩
  exact ⟨(latest 8 ⟨by decide,by decide⟩).trans (unchanged.trans
      (memLoad_memStore_kernel cm m (sp+8) (by decide) (by decide) _ s.scratch8)),
    (latest 24 ⟨by decide,by decide⟩).trans
      (memLoad_memStore_kernel cm k (sp+24) (by decide) (by decide) _ (f1.writable s.scratch24))⟩

end ProvableZdr.Llama2c.Compute.Forward.WeightedSum.Clear
