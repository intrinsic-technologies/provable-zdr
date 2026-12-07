import ProvableZdr.Mallocng.Malloc.SizeFields

namespace ProvableZdr.Mallocng.Malloc
open X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (KeptBytes AllInjective NumDisjoint)

private theorem extended_reads {m end_ : _} {r : Nat} (inj : AllInjective m) (le : r ≤ end_.toNat)
    (large : 5 ≤ r) (high : end_.toNat ≤ Memory.userLimit)
    (w4 : Writable image.code m (end_-4) 4) (w5 : Writable image.code m (end_-5) 1)
    (byte : memLoad m (end_-BitVec.ofNat 64 r) 8 = 0) :
    let z := extendedReserve m end_ (BitVec.ofNat 32 r)
    memLoad z (end_-BitVec.ofNat 64 r) 8 = 0 ∧ memLoad z (end_-4) 32 = BitVec.ofNat 32 r ∧ memLoad z (end_-5) 8 = 0 := by
  let d := memStore m (end_-4) (BitVec.ofNat 32 r)
  let z := extendedReserve m end_ (BitVec.ofNat 32 r)
  have kd : KeptBytes m d [(end_-4,4)] := .store _ _ _
  have kz : KeptBytes d z [(end_-5,1)] := .store _ _ _
  have injd := inj.of_space kd.space
  have e4 : (end_-4).toNat = end_.toNat-4 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega : 4 ≤ end_.toNat)
  have e5 : (end_-5).toNat = end_.toNat-5 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega : 5 ≤ end_.toNat)
  have er : (end_-BitVec.ofNat 64 r).toNat = end_.toNat-r := ProvableZdr.Llama2c.rsp_sub_toNat le
  have five : memLoad z (end_-5) 8 = 0 := memLoad_memStore_kernel image.code d _ (by decide) (by decide) _ (kd.writable w5)
  have dword : memLoad d (end_-4) 32 = BitVec.ofNat 32 r :=
    memLoad_memStore_kernel image.code m _ (by decide) (by decide) _ w4
  refine ⟨?_, (kz.load_disj injd w4.1 ?_).trans dword, five⟩
  · by_cases same : r = 5
    · subst r; exact five
    · apply Eq.trans ((kd.trans kz).load_disj inj (by omega) ?_) byte
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨w4.1,.inl (by dsimp only; omega)⟩
      · obtain rfl := List.mem_singleton.mp hx; exact ⟨w5.1,.inl (by dsimp only; omega)⟩
  · intro x hx; obtain rfl := List.mem_singleton.mp hx
    exact ⟨w5.1,.inr (by dsimp only; omega)⟩

/-- All values in musl's reserved tail are present after its last header store.
At reserve five the two zero stores target the same byte. -/
theorem setSize_tail {m : KernelData} {p end_ : BitVec 64} {idx off r} (inj : AllInjective m)
    (lo : 4 ≤ p.toNat) (room : p.toNat+r ≤ end_.toNat) (high : end_.toNat ≤ Memory.userLimit)
    (nul : 0 < r → Writable image.code m (end_-BitVec.ofNat 64 r) 1)
    (ext : 5 ≤ r → Writable image.code m (end_-4) 4 ∧ Writable image.code m (end_-5) 1) :
    let z := setSizeStore m p end_ idx off r
    (0 < r → memLoad z (end_-BitVec.ofNat 64 r) 8 = 0) ∧
      (5 ≤ r → memLoad z (end_-4) 32 = BitVec.ofNat 32 r ∧ memLoad z (end_-5) 8 = 0) := by
  let h := slotHeader m p idx off
  let t := tailStore h end_ r
  let z := setSizeStore m p end_ idx off r
  have kh := slotHeader_kept m p idx off
  have kt := tailStore_kept h end_ r
  have kf : KeptBytes t z [(p-3,1)] := .store _ _ _
  have er : (end_-BitVec.ofNat 64 r).toNat = end_.toNat-r := ProvableZdr.Llama2c.rsp_sub_toNat (by omega)
  have p3 : (p-3).toNat = p.toNat-3 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega : 3 ≤ p.toNat)
  have kept (a : BitVec 64) (n : Nat) (right : p.toNat ≤ a.toNat) (fit : a.toNat+n/8 ≤ Memory.userLimit) :
      memLoad z a n = memLoad t a n := by
    apply kf.load_disj (inj.of_space (kh.trans kt).space) fit
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact ⟨by dsimp only; omega,.inr (by dsimp only; omega)⟩
  by_cases zero : r = 0
  · exact ⟨fun pos => False.elim (by omega),fun large => False.elim (by omega)⟩
  let c := memStore h (end_-BitVec.ofNat 64 r) (0 : BitVec 8)
  have kc : KeptBytes h c [(end_-BitVec.ofNat 64 r,1)] := .store _ _ _
  have check : memLoad c (end_-BitVec.ofNat 64 r) 8 = 0 := memLoad_memStore_kernel image.code h _ (by decide)
    (by decide) _ (kh.writable (nul (by omega)))
  have term := kept (end_-BitVec.ofNat 64 r) 8 (by omega) (nul (by omega)).1
  by_cases large : 5 ≤ r
  · have e4 : (end_-4).toNat = end_.toNat-4 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega : 4 ≤ end_.toNat)
    have e5 : (end_-5).toNat = end_.toNat-5 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega : 5 ≤ end_.toNat)
    have ret : t = extendedReserve c end_ (BitVec.ofNat 32 r) := by simp [t,c,tailStore,zero,large]
    obtain ⟨w4,w5⟩ := ext large
    obtain ⟨a,b,d⟩ := extended_reads (inj.of_space (kh.trans kc).space) (by omega) large high
      ((kh.trans kc).writable w4) ((kh.trans kc).writable w5) check
    rw [← ret] at a b d
    exact ⟨fun _ => term.trans a, fun _ => ⟨(kept _ 32 (by omega) w4.1).trans b,(kept _ 8 (by omega) w5.1).trans d⟩⟩
  · have ret : t = c := by simp [t,c,tailStore,zero,large]
    rw [ret] at term
    exact ⟨fun _ => term.trans check,fun impossible => (large impossible).elim⟩

end ProvableZdr.Mallocng.Malloc
