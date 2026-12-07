import ProvableZdr.Llama2c.Musl.Fmt.Print.DecimalRoute
import ProvableZdr.Llama2c.Musl.Fmt.Print.WriterBytes
import ProvableZdr.Llama2c.Musl.Fmt.Print.StringBody

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86Proofs LinuxUser LinuxUserProofs Img Scan Stdio.Formats

attribute [local irreducible] X86Proofs.memStore

def signWord : ElfWord := ⟨signPtr,1⟩

theorem signValue : signWord.value=45#8 := by unfold signWord ElfWord.value; decide +kernel

private theorem minusBytes : ascii "-"=[45] := by decide +kernel

def signData (x : BitVec 32) : Bytes := if x.toInt<0 then ascii "-" else []

theorem signLength (x : BitVec 32) : (signData x).length=negative x := by
  by_cases neg : x.toInt<0 <;> simp only [signData,negative,neg,decide_true,decide_false,↓reduceIte,minusBytes] <;> rfl

theorem magnitudeFoot {m B} (x : BitVec 32) (fr : Region m B 336) :
    KeptBytes m (magnitudeMem m B x) [(B,328)] := by
  have scratch : Region m B 328 := by simpa using fr.sub 0 328 (by decide) (by decide)
  unfold magnitudeMem; split <;> kept_chain scratch

theorem decimalStoreFoot {m B} (x : BitVec 32) (fr : Region m B 336) :
    KeptBytes m (decimalStores m B x) [(B,328)] := by
  have before := magnitudeFoot x fr
  have len : (digitSpan x).length≤10 := intDigitsBound x
  have off : digitBase B x=B+u64 (232-(digitSpan x).length) := by
    unfold digitBase digitEnd
    rw [BitVec.sub_eq_iff_eq_add,BitVec.add_assoc,←BitVec.ofNat_add,Nat.sub_add_cancel (by omega)]
  have addr : (digitBase B x).toNat=B.toNat+(232-(digitSpan x).length) := by
    rw [off]; exact toNat_add_ofNat fr.low (by omega)
  have scratch : Region m B 328 := by simpa using fr.sub 0 328 (by decide) (by decide)
  have digit := before.extend (digitFoot fr x) (List.mem_singleton_self _) (by omega) (by omega) scratch.low
  unfold decimalStores decimalBodyMem
  kept_chain scratch

theorem decimalChunks {m B} (x : BitVec 32) (fr : Region m B 336)
    (table : TableAt m signWord [(B,328)]) :
    let after := decimalStores m B x
    memLoad after (B+64#64) 64=signPtr ∧
      chunk after signPtr (negative x)=signData x ∧ chunk after (digitBase B x) (digitSpan x).length=digitSpan x ∧
      memLoad after (B+136#64) 32=u32 (minimumDigits x) ∧
      memLoad after (B+112#64) 32=u32 (minimumDigits x+negative x) := by
  dsimp only
  have df := digitFoot fr x
  have fm := digitRegion fr x
  have room := fm.ofSpace df.space
  have total := decimalStoreFoot x fr
  constructor
  · unfold decimalStores decimalBodyMem
    scan_simp [room.skipL]
    rw [digitFieldsKept fr x 64 (by decide) (by decide)]
    unfold magnitudeMem; split <;> scan_simp [fr.hitL]
  refine ⟨?_,?_,?_,?_⟩
  · by_cases neg : x.toInt<0
    · have byte : memLoad (decimalStores m B x) signPtr 8=45#8 :=
        (total.load table.readable.1 table.apart).trans (table.load.trans signValue)
      have copied := chunk_eq (m:=decimalStores m B x) (p:=signPtr) (bs:=[45]) (by
        intro i hi; have eq : i=0 := by change i<1 at hi; omega
        subst i; simpa [u64] using byte)
      simpa only [negative,signData,neg,decide_true,↓reduceIte,minusBytes,Bool.toNat_true,List.length_singleton] using copied
    · simpa [negative,signData,neg] using chunkZero (decimalStores m B x) signPtr
  · have bytes := (digitData fm x).2
    let l := (digitSpan x).length
    have len : l≤10 := intDigitsBound x
    have off : digitBase B x=B+u64 (232-l) := by
      unfold digitBase digitEnd; rw [BitVec.sub_eq_iff_eq_add,BitVec.add_assoc,←BitVec.ofNat_add,Nat.sub_add_cancel (by omega)]
    have addr := toNat_add_ofNat room.low (by omega : 232-l<336)
    have low : (digitBase B x).toNat+l≤Memory.userLimit := by rw [off,addr]; have := room.low; omega
    have kept := (KeptBytes.store (digitStores m B x) (B+136#64) (u32 (minimumDigits x))).trans
      (KeptBytes.store _ (B+112#64) (u32 (minimumDigits x+negative x)))
    apply (chunkKept kept low ?_).trans bytes.chunk_eq
    intro w hw
    rw [off]
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl <;> by_cases z : l=0
    all_goals try (intro j hj; change j<l at hj; omega)
    all_goals apply room.apartAt (232-l) l _ 4 <;> first | omega | decide
  all_goals unfold decimalStores decimalBodyMem; scan_simp [room.hitL,room.skipL]

end ProvableZdr.Llama2c.Musl.Fmt.Print
