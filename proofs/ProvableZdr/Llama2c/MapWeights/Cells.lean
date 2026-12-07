import ProvableZdr.Llama2c.MapWeights.Layout

namespace ProvableZdr.Llama2c.MapWeights
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Compute.Forward

def pair (m : KernelData) (desc map : BitVec 64) (f : Weight) (i : Nat) :=
  memStore (memStore m (slot desc i) (qAddr map f i)) (slot desc i+8) (scaleAddr map f i)

theorem slotAt {desc : BitVec 64} {i : Nat} (low : desc.toNat+512≤Memory.userLimit) (hi : i<32) :
    (slot desc i).toNat=desc.toNat+16*i ∧ (slot desc i+8).toNat=desc.toNat+16*i+8 := by
  have a : (slot desc i).toNat=desc.toNat+16*i := toNat_add_ofNat low (by omega)
  have b : (slot desc i+8).toNat=(slot desc i).toNat+8 := toNat_add_ofNat (n:=16) (by omega) (by decide)
  exact ⟨a,by rw [b,a]⟩

theorem cellRoom {desc : BitVec 64} {m i} (wr : Writable Img.image.code m desc 512) (hi : i<32) :
    Writable Img.image.code m (slot desc i) 8 ∧ Writable Img.image.code m (slot desc i+8) 8 := by
  obtain ⟨a,b⟩ := slotAt wr.1 hi
  exact ⟨wr.sub (by omega) (by omega),wr.sub (by omega) (by omega)⟩

/-- The two machine stores initialize this layer without destroying pointers
    for any already installed layer. The whole write footprint fits in the
    allocated array of 32 descriptors. -/
theorem install {m map desc f i} (wr : Writable Img.image.code m desc 512) (inj : AllInjective m)
    (hi : i<32) (old : Descriptors m map desc f i) :
    Descriptors (pair m desc map f i) map desc f (i+1) ∧ KeptBytes m (pair m desc map f i) [(desc,512)] := by
  let base := slot desc i
  let mid := memStore m base (qAddr map f i)
  let end_ := pair m desc map f i
  have first : KeptBytes m mid [(base,8)] := KeptBytes.store ..
  have second : KeptBytes mid end_ [(base+8,8)] := KeptBytes.store ..
  have all := first.trans second
  have low := wr.1
  obtain ⟨a,b⟩ := slotAt low hi
  change base.toNat=desc.toNat+16*i at a
  change (base+8).toNat=desc.toNat+16*i+8 at b
  obtain ⟨wq,ws⟩ := cellRoom wr hi
  have oq : memLoad mid base 64=qAddr map f i := memLoad_memStore_kernel Img.image.code _ _ (by decide) (by decide) _ wq
  have os : memLoad end_ (base+8) 64=scaleAddr map f i :=
    memLoad_memStore_kernel Img.image.code _ _ (by decide) (by decide) _ (first.writable ws)
  have keepLast : memLoad end_ base 64=memLoad mid base 64 := by
    apply KeptBytes.load_disj (AllInjective.of_space first.space inj) second (by omega)
    intro r hr; obtain rfl := List.mem_singleton.mp hr
    exact ⟨by change (base+8).toNat+8≤_; omega,Or.inl (by change base.toNat+8≤(base+8).toNat; omega)⟩
  have earlier {x : BitVec 64} (before : x.toNat+8≤base.toNat) : memLoad end_ x 64=memLoad m x 64 := by
    apply KeptBytes.load_disj inj all (by omega)
    intro r hr
    rcases List.mem_cons.mp hr with rfl|one
    · exact ⟨by change base.toNat+8≤_; omega,.inl before⟩
    · obtain rfl := List.mem_singleton.mp one
      exact ⟨by change (base+8).toNat+8≤_; omega,.inl (by change x.toNat+8≤(base+8).toNat; omega)⟩
  constructor
  · constructor
    · intro j hj
      by_cases eq : j=i
      · subst j; exact keepLast.trans oq
      · have h : j<i := by omega
        have off := (slotAt low (Nat.lt_trans h hi)).1
        exact (earlier (by omega)).trans (old.quant j h)
    · intro j hj
      by_cases eq : j=i
      · subst j; exact os
      · have h : j<i := by omega
        have off := (slotAt low (Nat.lt_trans h hi)).2
        exact (earlier (by omega)).trans (old.scale j h)
  · apply (KeptBytes.refl m [(desc,512)]).absorb all
    intro r hr
    refine ⟨(desc,512),List.mem_singleton_self _,?_⟩
    rcases List.mem_cons.mp hr with rfl|one
    · exact ⟨by change desc.toNat≤base.toNat; omega,by change base.toNat+8≤desc.toNat+512; omega,low⟩
    · obtain rfl := List.mem_singleton.mp one
      exact ⟨by change desc.toNat≤(base+8).toNat; omega,by change (base+8).toNat+8≤desc.toNat+512; omega,low⟩

end ProvableZdr.Llama2c.MapWeights
