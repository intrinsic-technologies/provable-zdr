import ProvableZdr.Llama2c.Basic.Common

namespace ProvableZdr.Llama2c.Musl.Fmt.AtofFrame
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs

/-- All four release conversion functions share the same lowest stack address.
The first range holds decfloat's locals through x[0]. The second includes the
shallow saves and strtox's temporary FILE. -/
def ranges (bottom : BitVec 64) (depth : Nat) (extra : List Range := []) : List Range :=
  (bottom,100) :: (bottom+8000,depth-8000) :: extra

def Covers (W : List Range) (r : Range) : Prop :=
  ∃ w ∈ W, w.1.toNat ≤ r.1.toNat ∧ r.1.toNat+r.2 ≤ w.1.toNat+w.2 ∧
    w.1.toNat+w.2 ≤ Memory.userLimit

theorem coversStack {bottom : BitVec 64} {depth off n : Nat} {extra : List Range}
    (bounds : bottom.toNat + (depth+8) ≤ Memory.userLimit) (deep : 8000 ≤ depth)
    (within : off+n ≤ depth) (band : off+n≤100 ∨ 8000≤off) :
    Covers (ranges bottom depth extra) (bottom+BitVec.ofNat 64 off,n) := by
  have address := toNat_add_ofNat bounds (show off<depth+8 by omega)
  have upper := toNat_add_ofNat bounds (show 8000<depth+8 by omega)
  change (bottom+8000).toNat=bottom.toNat+8000 at upper
  rcases band with lo|hi
  · refine ⟨_,List.mem_cons_self,?_,?_,?_⟩ <;> dsimp only <;> omega
  · refine ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,?_,?_,?_⟩ <;> dsimp only <;> omega

theorem coversExtra {bottom : BitVec 64} {depth : Nat} {extra : List Range} {r : Range}
    (mem : r∈extra) (bound : r.1.toNat+r.2≤Memory.userLimit) :
    Covers (ranges bottom depth extra) r :=
  ⟨r,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem),Nat.le_refl _,Nat.le_refl _,bound⟩

theorem store {m k : KernelData} {W : List Range} {a : BitVec 64} {bits : Nat}
    (v : BitVec bits) (h : KeptBytes m k W) (cover : Covers W (a,bits/8)) :
    KeptBytes m (memStore k a v) W := by
  obtain ⟨w,mem,lo,hi,limit⟩ := cover
  exact h.extend (KeptBytes.store _ _ _) mem lo hi limit

theorem storeStack {m k : KernelData} {bottom : BitVec 64} {depth off bits : Nat} {extra : List Range}
    (v : BitVec bits) (h : KeptBytes m k (ranges bottom depth extra))
    (bounds : bottom.toNat+(depth+8)≤Memory.userLimit) (deep : 8000≤depth)
    (within : off+bits/8≤depth) (band : off+bits/8≤100 ∨ 8000≤off) :
    KeptBytes m (memStore k (bottom+BitVec.ofNat 64 off) v) (ranges bottom depth extra) :=
  store _ h (coversStack bounds deep within band)

theorem compose {m k z : KernelData} {bottom : BitVec 64} {depth inner : Nat} {W X : List Range}
    (before : KeptBytes m k (ranges bottom depth W))
    (inside : KeptBytes k z (ranges bottom inner X))
    (bounds : bottom.toNat+(depth+8)≤Memory.userLimit) (deep : 8000≤inner) (small : inner≤depth)
    (rest : ∀ r∈X, Covers (ranges bottom depth W) r) :
    KeptBytes m z (ranges bottom depth W) := by
  apply before.absorb inside
  intro r mem
  change Covers (ranges bottom depth W) r
  rcases List.mem_cons.mp mem with rfl|tail
  · exact ⟨_,List.mem_cons_self,Nat.le_refl _,Nat.le_refl _,by dsimp only; omega⟩
  rcases List.mem_cons.mp tail with rfl|other
  · exact coversStack (off:=8000) bounds (by omega) (by omega) (Or.inr (by decide))
  · exact rest _ other

/-- Publish the strengthened frame alongside the original function contract. -/
def withFrame (S : FnSpec KernelData) (T : S.Ctx → CFG.Output Value KernelData Reg.count → Prop) :
    FnSpec KernelData := {S with post := fun c o => S.post c o ∧ T c o}

theorem forget {img : Image KernelData} {f : Sym} {S : FnSpec KernelData}
    {T : S.Ctx → CFG.Output Value KernelData Reg.count → Prop} {cost : S.Ctx → Nat}
    (sat : SatisfiesWithin img f (withFrame S T) cost) : SatisfiesWithin img f S cost := by
  intro c args m pre
  obtain ⟨t,o,entry,run,post,frame⟩ := sat c args m pre
  exact ⟨t,o,entry,run,post⟩

end ProvableZdr.Llama2c.Musl.Fmt.AtofFrame
