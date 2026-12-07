import ProvableZdr.Llama2c.Musl.Fmt.Print.CoreString

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86Proofs LinuxUser LinuxUserProofs Img

private theorem slotOffset {c : Call} {B : BitVec 64} {off n : Nat} (sp : c.rsp=B+u64 off)
    (below : 8*n≤off) (i : Fin (n+1)) :
    StackWords.slot c i=B+u64 (off-8*i.val) := by
  have sum : off-8*i.val+8*i.val=off := Nat.sub_add_cancel (by have := i.isLt; omega)
  unfold StackWords.slot; rw [sp,BitVec.sub_eq_iff_eq_add,BitVec.add_assoc,←BitVec.ofNat_add,sum]

/-- Derive every slot and every physical separation used by a nested
strnlen or vfprintf call from a single injective stack region. -/
theorem regionSlots {c : Call} {B off n N} (fr : Region c.mem B N) (sp : c.rsp=B+u64 off)
    (below : 8*n≤off) (above : off+8≤N) : StackWords.Room n c := by
  constructor
  · intro i
    rw [slotOffset sp below]
    exact fr.readAt _ 8 (by omega) (by decide)
  · intro i _
    rw [slotOffset sp below]
    exact fr.writeAt _ 8 (by omega) (by decide)
  · intro i j ne
    rw [slotOffset sp below,slotOffset sp below]
    have diff : i.val≠j.val := fun eq => ne (Fin.ext eq)
    have hi := i.isLt; have hj := j.isLt
    exact fr.apartAt _ 8 _ 8 (by omega) (by omega) (by decide) (by decide) (by omega)

abbrev scanScratch (B : BitVec 64) : Range := (B-48#64,48)

theorem scanOffset (B : BitVec 64) (i : Strnlen.Slot) :
    B-8#64-u64 (8*i.val) = (scanScratch B).1 + u64 (40-8*i.val) := by
  have bound := i.isLt
  have sum : 40-8*i.val+8*i.val=40 := Nat.sub_add_cancel (by change i.val<6 at bound; omega)
  rw [BitVec.sub_eq_iff_eq_add,BitVec.add_assoc,←BitVec.ofNat_add,sum]
  unfold scanScratch; bv_omega

theorem strnlenRoom {c : Call} {B} (fr : Region c.mem (scanScratch B).1 48) (sp : c.rsp=B-8#64) :
    StackWords.Room 5 c := by
  apply regionSlots (off:=40) fr _ (by decide) (by decide)
  rw [sp]; unfold scanScratch; bv_omega

theorem scanSaveFoot {m B} {d : Call} (fr : Region m (scanScratch B).1 48) (sp : d.rsp=B-8#64)
    (spills : List (Strnlen.Slot × BitVec 64)) : KeptBytes m (StackWords.save d spills m) [scanScratch B] := by
  apply (KeptBytes.refl ..).absorb (StackWords.save_kept d spills m)
  intro w hw
  obtain ⟨⟨i,x⟩,_,rfl⟩ := List.mem_map.mp hw
  refine ⟨_,List.mem_singleton_self _,?_,?_,fr.low⟩
  all_goals change _ ≤ _
  all_goals dsimp only [Prod.fst,Prod.snd,StackWords.slot]
  all_goals rw [sp,scanOffset B i]
  all_goals have addr := toNat_add_ofNat fr.low (by omega : 40-8*i.val < 48)
  all_goals change ((scanScratch B).1+u64 (40-8*i.val)).toNat=(scanScratch B).1.toNat+(40-8*i.val) at addr
  all_goals dsimp only [scanScratch,Prod.fst,Prod.snd] at addr ⊢
  all_goals omega

end ProvableZdr.Llama2c.Musl.Fmt.Print
