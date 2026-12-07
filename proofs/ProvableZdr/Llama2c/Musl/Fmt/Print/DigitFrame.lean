import ProvableZdr.Llama2c.Musl.Fmt.Print.DecimalData

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86Proofs LinuxUser LinuxUserProofs Img Scan

abbrev magnitude (x : BitVec 32) := x.toInt.natAbs
abbrev digitSpan (x : BitVec 32) := digits (magnitude x)
abbrev digitEnd (B : BitVec 64) := B+232#64
abbrev digitBase (B : BitVec 64) (x : BitVec 32) := digitEnd B-u64 (digitSpan x).length
abbrev digitStores (m : KernelData) (B : BitVec 64) (x : BitVec 32) :=
  prependDigits (magnitudeMem m B x) (digitEnd B) (digitSpan x).reverse

private theorem digitOffset {l : Nat} (small : l≤232) (B : BitVec 64) :
    digitEnd B-u64 l = B+u64 (232-l) := by
  rw [BitVec.sub_eq_iff_eq_add,BitVec.add_assoc,←BitVec.ofNat_add,Nat.sub_add_cancel small]

theorem digitRoom {m B} (fr : Region m B 336) (x : BitVec 32) :
    DigitRoom m (digitEnd B) (digitSpan x).length := by
  intro j pos le
  have len : (digitSpan x).length≤10 := intDigitsBound x
  rw [digitOffset (by omega)]
  exact fr.writeAt _ 1 (by omega) (by decide)

theorem digitRegion {m B} (fr : Region m B 336) (x : BitVec 32) :
    Region (magnitudeMem m B x) B 336 := by
  apply fr.ofSpace
  unfold magnitudeMem; split <;> simp only [space_memStore]

theorem digitFoot {m B} (fr : Region m B 336) (x : BitVec 32) :
    KeptBytes (magnitudeMem m B x) (digitStores m B x) [(digitBase B x,(digitSpan x).length)] :=
  (digitData (digitRegion fr x) x).1

/-- Width, precision, sign, magnitude and other fields below the local
24-byte digit buffer retain their values across all division-loop stores. -/
theorem digitFieldsKept {m B} (fr : Region m B 336) (x : BitVec 32)
    (a : Nat) {w : Nat} (below : a+w/8≤222) (pos : 0<w/8) :
    memLoad (digitStores m B x) (B+u64 a) w=memLoad (magnitudeMem m B x) (B+u64 a) w := by
  have f := digitRegion fr x
  have len : (digitSpan x).length≤10 := intDigitsBound x
  apply (digitFoot fr x).load (f.readAt a _ (by omega) pos).1
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  rw [show digitBase B x = B+u64 (232-(digitSpan x).length) from digitOffset (by omega) _]
  by_cases z : (digitSpan x).length=0
  · intro i hi j hj; omega
  · exact f.apartAt a _ _ _ (by omega) (by omega) pos (by omega) (by omega)

theorem digitMagnitude {m B} (fr : Region m B 336) (x : BitVec 32)
    (arg : memLoad m (B+192#64) 64=x.signExtend 64) :
    memLoad (digitStores m B x) (B+192#64) 64=u64 (magnitude x) := by
  rw [digitFieldsKept fr x 192 (by decide) (by decide)]
  unfold magnitudeMem
  split
  · scan_simp [fr.skipL,fr.hitL]
  · rename_i pos
    have natural := Int.natAbs_of_nonneg (Int.le_of_not_gt pos)
    have eq : x.signExtend 64=u64 (magnitude x) := by unfold BitVec.signExtend; rw [←natural]; rfl
    scan_simp [fr.skipL,arg,eq]

end ProvableZdr.Llama2c.Musl.Fmt.Print
