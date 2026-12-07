import ProvableZdr.Mallocng.Malloc.SizeRun
import ProvableZdr.Mallocng.GroupGeometry

namespace ProvableZdr.Mallocng.Malloc
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word AllInjective KeptBytes NumDisjoint)

theorem setSize_kept (m : KernelData) (p end_ : BitVec 64) (idx : BitVec 8) (off : BitVec 16) (r : Nat) :
    KeptBytes m (setSizeStore m p end_ idx off r)
      ([(p-3,1),(p-2,2)] ++ tailWrites end_ r ++ [(p-3,1)]) :=
  ((slotHeader_kept m p idx off).trans (tailStore_kept _ end_ r)).trans
    (KeptBytes.store _ (p-3) (sizeByte idx r))

private theorem tail_before {m : KernelData} {end_ p a : BitVec 64} {r width : Nat} (inj : AllInjective m)
    (room : p.toNat+r ≤ end_.toNat) (high : end_.toNat ≤ Memory.userLimit)
    (below : a.toNat+width/8 ≤ p.toNat) :
    memLoad (tailStore m end_ r) a width = memLoad m a width := by
  apply (tailStore_kept m end_ r).load_disj inj (by omega)
  intro x hx
  obtain ⟨b,e⟩ := tailWrites_within room hx
  exact ⟨by omega, .inl (by dsimp; omega)⟩

/-- The p[-4] check survives, and the final offset and size byte have the
values written by the executable. All three loads use the final store. -/
theorem setSize_header {m p end_ idx off r} (inj : AllInjective m)
    (lo : 4 ≤ p.toNat) (room : p.toNat+r ≤ end_.toNat) (high : end_.toNat ≤ Memory.userLimit)
    (w8 : Writable image.code m (p-3) 1) (w16 : Writable image.code m (p-2) 2)
    (check : memLoad m (p-4) 8 = 0) :
    let z := setSizeStore m p end_ idx off r
    memLoad z (p-4) 8 = 0 ∧ memLoad z (p-3) 8 = sizeByte idx r ∧ memLoad z (p-2) 16 = off := by
  let h := slotHeader m p idx off
  let t := tailStore h end_ r
  have kh := slotHeader_kept m p idx off
  have kt := tailStore_kept h end_ r
  have injh := inj.of_space kh.space
  have injt := injh.of_space kt.space
  have kf : KeptBytes t (setSizeStore m p end_ idx off r) [(p-3,1)] := .store _ _ _
  have p4 : (p-4).toNat = p.toNat-4 := ProvableZdr.Llama2c.rsp_sub_toNat lo
  have p3 : (p-3).toNat = p.toNat-3 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega : 3 ≤ p.toNat)
  have p2 : (p-2).toNat = p.toNat-2 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega : 2 ≤ p.toNat)
  have at4 : memLoad h (p-4) 8 = 0 := by
    refine (kh.load_disj inj (by omega) ?_).trans check
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨w8.1,.inl (by dsimp only; omega)⟩
    · obtain rfl := List.mem_singleton.mp hw; exact ⟨w16.1,.inl (by dsimp only; omega)⟩
  have at2 : memLoad h (p-2) 16 = off := memLoad_memStore_kernel image.code (memStore m (p-3) idx) _
      (by decide) (by decide) _ (w16.memStore _ _)
  have below4 : memLoad t (p-4) 8 = 0 := (tail_before injh room high (by omega)).trans at4
  have below2 : memLoad t (p-2) 16 = off := (tail_before injh room high (by omega)).trans at2
  refine ⟨(kf.load_disj injt (by omega) ?_).trans below4, ?_, (kf.load_disj injt (by omega) ?_).trans below2⟩
  · intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact ⟨w8.1,.inl (by dsimp only; omega)⟩
  · exact memLoad_memStore_kernel image.code t (p-3) (by decide) (by decide) _ (kt.writable (kh.writable w8))
  · intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact ⟨w8.1,.inr (by dsimp only; omega)⟩

end ProvableZdr.Mallocng.Malloc
