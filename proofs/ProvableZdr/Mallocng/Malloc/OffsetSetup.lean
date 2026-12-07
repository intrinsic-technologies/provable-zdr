import ProvableZdr.Mallocng.Malloc.OffsetEntry
import ProvableZdr.Mallocng.Malloc.CycleFrame

namespace ProvableZdr.Mallocng.Malloc
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word StepsLe)

structure OffsetReady (v w : Regs) (m : KernelData) (g : Meta) (i n : Nat) : Prop where
  start : word w 0 = g.slotStart i
  delta : word w 1 = BitVec.ofNat 64 (g.stride-4-n)
  raw : word w 2 = (rawByte m (g.slotStart i) ((word v 3).setWidth 8)).setWidth 64
  stop : word w 6 = HeapState.slotEnd g i
  slack : word w 7 = BitVec.ofNat 64 ((g.stride-4-n)/16)
  kept : EntryKeeps v w

/-- Initialize the slot start, usable end, candidate offset and slack. A reused
slot obtains its candidate from the stored 16-bit displacement. All loads come
from the heap invariant, including the trap guard. -/
theorem setup_offset {E H m g} (v : Regs) (st : List (Frame KernelData)) (i n : Nat) (inv : HeapInv E m H)
    (hg : g ∈ H.metas) (idx : i≤g.lastIdx) (fits : n+4≤g.stride)
    (str : word v 2=BitVec.ofNat 64 g.stride) (index : word v 13=BitVec.ofNat 64 i)
    (req : word v 5=BitVec.ofNat 64 n) (greg : word v 15=g.addr) :
    ∃ w, StepsLe image 64 (blk 56 Fn.__libc_malloc_impl.b56 v m st) (blk 60 Fn.__libc_malloc_impl.b60 w m st) ∧
      OffsetReady v w m g i n := by
  let b := g.slotStart i
  let size := BitVec.ofNat 64 g.stride
  let ix := BitVec.ofNat 64 i
  have f := MetaFacts.of_fields fun a ha => inv.2.1.fields a (HeapState.mem_fields_meta hg ha)
  have start : g.group+ix*size+16 = b := by
    unfold b Meta.slotStart Meta.storage ix size
    rw [← BitVec.ofNat_mul,Nat.mul_comm i]; bv_omega
  have tag : g.group+ix*size+13 = b-3 := by rw [← start]; bv_omega
  have upper := inv.1.extentLow hg
  have le : g.stride*(i+1)≤g.stride*(g.lastIdx+1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ idx)
  have low : g.stride<2^64 := by unfold Memory.userLimit at upper; rw [Nat.mul_succ] at le; omega
  have eb : b.toNat = g.group.toNat+16+g.stride*i := inv.1.slotStartNat hg (Nat.le_succ_of_le idx)
  have p3 : (b-3).toNat=b.toNat-3 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega : 3≤b.toNat)
  have p2 : (b-2).toNat=b.toNat-2 := ProvableZdr.Llama2c.rsp_sub_toNat (by omega : 2≤b.toNat)
  obtain ⟨root,_,prov,reg,part⟩ := inv.1.groupRoot g hg
  have rd := (inv.2.1.rw _ reg rfl).1
  obtain ⟨lo,hi⟩ := part
  change root.group.toNat ≤ g.group.toNat at lo
  change g.group.toNat+(16+g.stride*(g.lastIdx+1)) ≤ root.group.toNat+root.maplen*4096 at hi
  have stopN : b.toNat+g.stride ≤ root.group.toNat+root.maplen*4096 := by rw [Nat.mul_succ] at le; omega
  have rd3 : Readable m (b-3) 1 := rd.sub (by dsimp only; omega) (by dsimp only; omega)
  have rd2 : Readable m (b-2) 2 := rd.sub (by dsimp only; omega) (by dsimp only; omega)
  have sent : (⟨b-4,1,0⟩ : Field) ∈ HeapState.groupFieldsOf g := List.mem_append_right _
    (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩)
  have chk := inv.2.1.fields _ (HeapState.mem_fields_group hg sent)
  have delta : size-BitVec.ofNat 64 n-4=BitVec.ofNat 64 (g.stride-4-n) := by
    apply BitVec.eq_of_toNat_eq
    simp only [size,BitVec.toNat_sub,BitVec.toNat_ofNat,show (4:BitVec 64).toNat=4 from rfl]; omega
  have div : BitVec.ofNat 64 (g.stride-4-n) >>> 4 = BitVec.ofNat 64 ((g.stride-4-n)/16) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]; omega
  have endEq : b+size-4=HeapState.slotEnd g i := by
    have eq : BitVec.ofNat 64 (g.stride-4)+4=size := by
      change BitVec.ofNat 64 (g.stride-4)+BitVec.ofNat 64 4=_
      rw [← BitVec.ofNat_add,Nat.sub_add_cancel (by omega : 4≤g.stride)]
    change b+size-4=b+BitVec.ofNat 64 (g.stride-4)
    bv_omega
  obtain ⟨u,branch,u0,u1,u2,u6,u7,ku⟩ := b56_setup v m st g.group size ix (BitVec.ofNat 64 n)
    (greg ▸ f.group.1) (greg ▸ f.group.2) str index req (tag ▸ rd3)
  rw [start] at branch u0 u6
  have tail (w : Regs) (base : word w 0=b) := b58_checked w m st b base chk.1 chk.2
  by_cases zero : memLoad m (b-3) 8=0
  · rw [ite_eq_left zero] at branch
    obtain ⟨w,e,k⟩ := tail u u0
    have reg (i : Nat) (hi : i<Reg.count := by decide) (ne : i≠19 := by decide) := congrArg (Value.get 64) (k i hi ne)
    refine ⟨w,((StepsLe.blockAt (n:=32) func_malloc branch (by decide)).trans (StepsLe.blockAt (n:=8) func_malloc e (by decide))).mono (by decide),
      (reg 0).trans u0,(reg 1).trans (u1.trans delta),?_,(reg 6).trans (u6.trans endEq),?_,
      fun j hj h0 h1 h2 h6 h7 h13 hz => (k j hj hz).trans (ku j hj h0 h1 h2 h6 h7 h13 hz)⟩
    · change word w 2 = (rawByte m b ((word v 3).setWidth 8)).setWidth 64
      simpa only [word,rawByte,ite_eq_left zero] using (reg 2).trans u2
    · exact (reg 7).trans (u7.trans (by rw [delta,div]))
  · rw [ite_eq_right zero] at branch
    obtain ⟨y,e57,y2,ky⟩ := b57_reuse u m st b u0 rd2
    have base := (congrArg (Value.get 64) (ky 0 (by decide) (by decide))).trans u0
    obtain ⟨w,e,k⟩ := tail y base
    have reg (i : Nat) (hi : i<Reg.count := by decide) (n2 : i≠2 := by decide) (nz : i≠19 := by decide) :=
      congrArg (Value.get 64) ((k i hi nz).trans (ky i hi n2))
    refine ⟨w,(((StepsLe.blockAt (n:=32) func_malloc branch (by decide)).trans (StepsLe.blockAt (n:=12) func_malloc e57 (by decide))).trans
      (StepsLe.blockAt (n:=8) func_malloc e (by decide))).mono (by decide),
      (reg 0).trans u0,(reg 1).trans (u1.trans delta),?_,(reg 6).trans (u6.trans endEq),?_,
      fun j hj h0 h1 h2 h6 h7 h13 hz => ((k j hj hz).trans (ky j hj h2)).trans (ku j hj h0 h1 h2 h6 h7 h13 hz)⟩
    · change word w 2 = (rawByte m b ((word v 3).setWidth 8)).setWidth 64
      simpa only [word,rawByte,ite_eq_right zero] using (congrArg (Value.get 64) (k 2 (by decide) (by decide))).trans y2
    · exact (reg 7).trans (u7.trans (by rw [delta,div]))

end ProvableZdr.Mallocng.Malloc
