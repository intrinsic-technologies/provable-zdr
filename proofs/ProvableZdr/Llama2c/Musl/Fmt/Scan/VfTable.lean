import ProvableZdr.Llama2c.Musl.Fmt.Scan.VfState

/-! The digit and jump tables remain readable until the first assignment.
The public contract permits the destination to alias a table byte. Until the
assignment that byte still has its entry value, including at any alias. -/

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

private theorem byteAlias {m : KernelData} {a b : BitVec 64}
    (ha : a.toNat < Memory.userLimit) (hb : b.toNat < Memory.userLimit)
    (eq : Memory.location (Memory.space m) a.toNat = Memory.location (Memory.space m) b.toNat) :
    memByte m a = memByte m b := by
  rw [memByte_kernel _ _ ha, memByte_kernel _ _ hb]
  unfold Memory.byte
  rw [eq]

theorem VfFrame.table {c : VfCall} {B p : BitVec 64} {gp : BitVec 32} {m : KernelData}
    (pre : VfPre c B p) (h : VfFrame c B p gp (memLoad c.mem c.dst 8) m) : TableAt m := by
  have low : 4278436 + 477 ≤ Memory.userLimit := by decide
  have fl := pre.low
  have al := pre.apReg.low
  have dl := pre.dstW.1
  have dest : memByte m c.dst = memByte c.mem c.dst := by
    simpa using memByte_of_memLoad_eq h.dstv 0 (by decide)
  have load {x : BitVec 64} {r : Nat} (lo : 4278436 ≤ x.toNat)
      (hi : x.toNat + r / 8 ≤ 4278436 + 477) :
      memLoad m x r = memLoad c.mem x r := by
    apply memLoad_congr
    intro i ilt
    let a := x + BitVec.ofNat 64 i
    have ai : a.toNat = x.toNat + i := toNat_add_ofNat (n := r / 8) (Nat.le_trans hi low) ilt
    change memByte m a = memByte c.mem a
    by_cases eq : Memory.location (Memory.space c.mem) a.toNat = Memory.location (Memory.space c.mem) c.dst.toNat
    · exact (byteAlias (by omega) (by omega) (h.space ▸ eq)).trans
        (dest.trans (byteAlias (by omega) (by omega) eq).symm)
    · apply h.kept.bytes _ (by omega)
      intro w hw
      simp only [VfCall.foot, List.mem_cons, List.not_mem_nil, or_false] at hw
      have low' : (4278436#64 : BitVec 64).toNat + 477 ≤ Memory.userLimit := low
      rcases hw with rfl | rfl | rfl | rfl
      · exact Apart.within pre.tabFrame low' fl (by simp only [BitVec.reduceToNat]; omega)
          (by simp only [BitVec.reduceToNat]; omega) (Nat.le_refl _) (by dsimp only; omega)
      · exact Apart.within pre.tabFile low' pre.sep.left.low (by simp only [BitVec.reduceToNat]; omega)
          (by simp only [BitVec.reduceToNat]; omega) (Nat.le_refl _) (Nat.le_refl _)
      · exact Apart.within pre.tabAp low' al (by simp only [BitVec.reduceToNat]; omega)
          (by simp only [BitVec.reduceToNat]; omega) (Nat.le_refl _) (by dsimp only; omega)
      · intro j hj k hk cell e1 e2
        have : j = 0 := by omega
        have : k = 0 := by change k < 1 at hk; omega
        subst j; subst k
        exact eq (by simpa using e1.trans e2.symm)
  refine ⟨h.kept.readable pre.tab.read, ?_, h.kept.readable pre.tab.jumpXRead,
    (load (by decide) (by decide)).trans pre.tab.jumpX, h.kept.readable pre.tab.jumpHHRead,
    (load (by decide) (by decide)).trans pre.tab.jumpHH⟩
  intro i hi
  have ei := toNat_add_ofNat pre.tab.read.1 hi
  rw [load (by rw [ei]; simp only [BitVec.reduceToNat]; omega)
    (by rw [ei]; simp only [BitVec.reduceToNat]; omega)]
  exact pre.tab.bytes i hi

end ProvableZdr.Llama2c.Musl.Fmt.Scan
