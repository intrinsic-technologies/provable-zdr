import ProvableZdr.Mallocng.AllocSlot.MappedHeader

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word)

def bumpMmapCounter (m : KernelData) : KernelData :=
  memStore m (ctxAddr+12) (memLoad m (ctxAddr+12) 32+1)

/-- Register value chosen by the signed clamp in block 68. -/
private def firstActiveWord (q count : Nat) : BitVec 32 :=
  let sub := (BitVec.ofNat 64 q).setWidth 32-1
  let num := (BitVec.ofNat 64 count).setWidth 32
  let x := if ((cmpSpec sub num).SF == (cmpSpec sub num).OF) then
    (BitVec.ofNat 64 (count-1)).setWidth 32 else sub
  if (!(testFlags (x &&& x)).SF.getD false) then x else 0

private theorem firstActive : ∀ q, q<256 → ∀ count, count<33 → 0<count →
    (firstActiveWord q count).setWidth 64=BitVec.ofNat 64 (min (count-1) (q-1)) := by
  set_option maxRecDepth 4096 in decide +kernel

theorem b68_mapped (v : Regs) (m : KernelData) (s : List (Frame KernelData)) {q count : Nat}
    (quot : q<256) (pos : 0<count) (bound : count≤32) (arg : word v 0=BitVec.ofNat 64 q)
    (cnt : word v 3=BitVec.ofNat 64 count) (last : word v 8=BitVec.ofNat 64 (count-1))
    (wr : Writable image.code m (ctxAddr+12) 4) :
    ∃ w, (blk 68 Fn.alloc_slot.b68 v m s).blockStep image = .next (blk 69 Fn.alloc_slot.b69 w (bumpMmapCounter m) s) ∧
      word w 2=BitVec.ofNat 64 count ∧ word w 7=BitVec.ofNat 64 (min (count-1) (q-1)) ∧
      ∀ j (hj : j<Reg.count), j≠0 → j≠2 → j≠7 → j≠20 → w[j]=v[j] := by
  have rip : place_alloc_slot.pc Fn.alloc_slot.code 285 + 7+
      BitVec.signExtend 64 (place_alloc_slot.rel32 Fn.alloc_slot.code 7)=ctxAddr+12 := by decide +kernel
  simp only [word] at arg cnt last
  rw [Thread.blockStep_enter func_alloc_slot,Fn.alloc_slot.b68_eval]
  simp only [rip,wr,arg,cnt,last,↓reduceIte]
  refine ⟨?_,?jump,?count,?active,?keeps⟩
  case jump => alloc_slot_jump
  case count =>
    exact (show ∀ n, n<33 → ((BitVec.ofNat 64 n).setWidth 32).signExtend 64=BitVec.ofNat 64 n by decide) count (by omega)
  case active => exact firstActive q quot count (by omega) pos
  case keeps => alloc_slot_regs

end ProvableZdr.Mallocng.AllocSlot
