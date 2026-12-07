import ProvableZdr.Llama2c.Musl.Fmt.Print.Digits

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86Proofs LinuxUser LinuxUserProofs Img

structure DigitBytes (m : KernelData) (base : BitVec 64) (bytes : List UInt8) : Prop where
  atByte : ∀ i (hi : i<bytes.length), memLoad m (base + u64 i) 8=bytes[i].toBitVec

/-- Prepending the bytes of a reversed digit list fills the indicated
interval and preserves every byte physically apart from that interval. -/
theorem prependBytes (xs : List UInt8) {m p N} (room : Region m p N) (fits : xs.length≤N) :
    let after := prependDigits m (p+u64 xs.length) xs
    KeptBytes m after [(p,xs.length)] ∧ DigitBytes after p xs.reverse := by
  induction xs generalizing m with
  | nil =>
    exact ⟨KeptBytes.refl ..,⟨by simp⟩⟩
  | cons b rest ih =>
    have low : p.toNat+(rest.length+1)≤Memory.userLimit := Nat.le_trans (Nat.add_le_add_left fits p.toNat) room.low
    have atEnd := toNat_add_ofNat low (by omega : rest.length < rest.length+1)
    change (p+u64 rest.length).toNat = p.toNat+rest.length at atEnd
    have addr : p + u64 (b::rest).length - 1#64 = p+u64 rest.length := by
      simp only [List.length_cons,u64,BitVec.ofNat_add]; bv_omega
    dsimp only [prependDigits]
    rw [addr]
    let first := memStore m (p+u64 rest.length) b.toBitVec
    have sub : Region first p N := room.store _ _
    have fit : rest.length+1≤N := fits
    obtain ⟨foot,bytes⟩ := ih sub (by omega)
    have stores := KeptBytes.store m (p+u64 rest.length) b.toBitVec
    have firstFoot : KeptBytes m first [(p,(b::rest).length)] :=
      (KeptBytes.refl ..).extend stores (List.mem_singleton_self _) (by omega) (by change (p+u64 rest.length).toNat+1≤p.toNat+(rest.length+1); omega) low
    refine ⟨firstFoot.extend foot (List.mem_singleton_self _) (by omega) (by simp) low,?_⟩
    rw [List.reverse_cons]
    constructor
    intro i hi
    by_cases lit : i<rest.reverse.length
    · rw [List.getElem_append_left lit]; exact bytes.atByte i lit
    · have last : i=rest.length := by simp only [List.length_reverse,List.length_append,List.length_singleton] at lit hi; omega
      subst i
      rw [List.getElem_append_right (by omega)]
      simp only [List.length_reverse,Nat.sub_self,List.getElem_cons_zero]
      have off : Apart first (p+u64 rest.length) 1 p rest.length := by
        apply sub.injective.apart <;> intros <;> omega
      rw [foot.load (by change _+1≤_; omega) (fun w hw => List.mem_singleton.mp hw ▸ off)]
      exact room.load_store_self rest.length (by decide) (by decide) (by change rest.length+1≤N; omega) (by decide) _

end ProvableZdr.Llama2c.Musl.Fmt.Print
