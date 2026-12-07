import ProvableZdr.Llama2c.Game.Carry
import ProvableZdr.Llama2c.Musl.Stdio.HeapMemory

namespace ProvableZdr.Llama2c.Composition.Concrete

open X86 X86Proofs LinuxUser LinuxUserProofs Llama2c Musl.Stdio Mallocng

/-- Transport the two shared fopen image facts across the actual native heap post. -/
theorem imageAfterHeap {l : Launch} {c : Call} {H J : HeapState} {keep o depth request}
    (old : HeapInv (heapEnv l) c.mem H)
    (post : HeapPost ⟨c,heapEnv l,H,0x418078,keep⟩ o J depth request)
    (scratchFloor : 0x416fe0 ≤ (scratchBase ⟨c,heapEnv l,H,0x418078,keep⟩ depth).toNat)
    (image : RodataAtLaunch c.mem) (gotWord : memLoad c.mem 0x416fd8 64 = 0x40ef2c) :
    RodataAtLaunch o.store ∧ memLoad o.store 0x416fd8 64 = 0x40ef2c := by
  let hc : HeapCall := ⟨c,heapEnv l,H,0x418078,keep⟩
  change 0x416fe0 ≤ (scratchBase hc depth).toNat at scratchFloor
  have imageByte {p : Ptr} (f : FileHeap.Foreign hc.E p 1) (hi : p.toNat < 0x416fe0) :
      memByte o.store p = memByte c.mem p := by
    apply post.frame.bytes
    · exact Nat.lt_of_lt_of_le hi (by decide)
    · simpa only [Nat.add_zero] using FileHeap.offHeap (c:=hc) old post f 0 (by decide)
    · intro w member
      simp only [ownWrites,scratch,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl
      · change ¬ (0x417400 ≤ p.toNat ∧ _); omega
      · change ¬ (0x4180ac ≤ p.toNat ∧ _); omega
      · change ¬ ((scratchBase hc depth).toNat ≤ p.toNat ∧ _); omega
  have rom {p : Ptr} {n : Nat} (lo : 0x413000 ≤ p.toNat) (hi : p.toNat+n ≤ 0x415de8) :
      FileHeap.Foreign hc.E p n :=
    ⟨(0x413000,0x2de8),List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),lo,hi⟩
  have rodata : RodataAtLaunch o.store := by
    refine ⟨fun p n lo hi => FileHeap.foreignReadable (c:=hc) old post (rom lo hi)
      (image.access p n lo hi),?_,post.inj⟩
    intro p lo hi
    exact (imageByte (rom lo (by omega)) (by omega)).trans (image.byte p lo hi)
  have got : memLoad o.store 0x416fd8 64 = 0x40ef2c := by
    rw [←gotWord]
    apply memLoad_congr
    intro i hi
    have addr := toNat_add_ofNat (a := (0x416fd8 : Ptr)) (n:=8) (by decide) hi
    apply imageByte
    · refine ⟨(0x416fa0,0x1220),List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))),?_,?_⟩
      · rw [addr]; change 0x416fa0 ≤ 0x416fd8+i; omega
      · rw [addr]; change 0x416fd8+i+1 ≤ 0x416fa0+0x1220; omega
    · rw [addr]; change 0x416fd8+i < 0x416fe0; omega
  exact ⟨rodata,got⟩

end ProvableZdr.Llama2c.Composition.Concrete
