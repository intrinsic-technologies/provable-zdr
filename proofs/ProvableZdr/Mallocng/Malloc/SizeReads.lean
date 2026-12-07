import ProvableZdr.Mallocng.Malloc.SizeFrame

namespace ProvableZdr.Mallocng.Malloc
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Range AllInjective KeptBytes NumDisjoint)

theorem slotHeader_index {m p idx off} (inj : AllInjective m) (lo : 4 ≤ p.toNat)
    (wr : Writable image.code m (p-3) 1) (offsetLow : (p-2).toNat+2 ≤ Memory.userLimit) :
    memLoad (slotHeader m p idx off) (p-3) 8 = idx := by
  let first := memStore m (p-3) idx
  have hi := wr.1
  have p3 : (p-3).toNat = p.toNat-3 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega : 3 ≤ p.toNat)
  have p2 : (p-2).toNat = p.toNat-2 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega : 2 ≤ p.toNat)
  have a : KeptBytes m first [(p-3,1)] := .store _ _ _
  have b : KeptBytes first (slotHeader m p idx off) [(p-2,2)] := .store _ _ _
  have byte : memLoad first (p-3) 8 = idx := memLoad_memStore_kernel image.code m _ (by decide) (by decide) _ wr
  apply Eq.trans (b.load_disj (inj.of_space a.space) wr.1 ?_) byte
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  exact ⟨offsetLow, .inl (by dsimp only; omega)⟩

theorem tailWrites_within {end_ p : BitVec 64} {r : Nat} (room : p.toNat + r ≤ end_.toNat)
    {w : Range} (site : w ∈ tailWrites end_ r) :
    p.toNat ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ end_.toNat := by
  unfold tailWrites at site
  split at site
  · cases site
  · rename_i nz
    rcases List.mem_cons.mp site with rfl | site
    · have at_ : (end_-BitVec.ofNat 64 r).toNat = end_.toNat - r := ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
      exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    · split at site
      · rename_i five
        have e4 : (end_-4).toNat = end_.toNat -4 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega : 4 ≤ end_.toNat)
        have e5 : (end_-5).toNat = end_.toNat -5 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega : 5 ≤ end_.toNat)
        rcases List.mem_cons.mp site with rfl | site
        · exact ⟨by dsimp only; omega, by dsimp only; omega⟩
        · obtain rfl := List.mem_singleton.mp site; exact ⟨by dsimp only; omega, by dsimp only; omega⟩
      · cases site

theorem tailStore_index {m p end_ r} (inj : AllInjective m) (lo : 4 ≤ p.toNat)
    (room : p.toNat + r ≤ end_.toNat) (high : end_.toNat ≤ Memory.userLimit) :
    memLoad (tailStore m end_ r) (p-3) 8 = memLoad m (p-3) 8 := by
  have p3 : (p-3).toNat = p.toNat-3 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega : 3 ≤ p.toNat)
  apply (tailStore_kept m end_ r).load_disj inj (by omega)
  intro x hx
  obtain ⟨begin_, stop⟩ := tailWrites_within room hx
  exact ⟨by omega, .inl (by dsimp; omega)⟩

end ProvableZdr.Mallocng.Malloc
