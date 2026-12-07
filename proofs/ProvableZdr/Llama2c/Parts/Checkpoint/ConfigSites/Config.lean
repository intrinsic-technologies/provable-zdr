import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSiteStages

namespace ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites

open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete Mallocng Musl.Stdio Img Llama2c.Calls Llama2c.ReadCheckpoint
open Llama2c.ReadCheckpoint.CheckpointReadObligations

/-- The classifier call's stack push preserves the seven words written by the
    config fread, including when its result was assembled across refills. -/
theorem configAtPush {c initial inode pages body o rs w} {s : KernelState}
    (item : TimerItem c 488 initial inode pages body 8)
    (width : Fread.size c = 28) (dst : Fread.dst c = c.rsp + 200)
    (post : Fread.Timer.regularSpec.post c o rs) (full : word o.values 0 = 1)
    (regs : HeaderRegs o.values w)
    (store : s.external = memStore o.store (slot w) (0x40202b : Ptr)) :
    CheckpointConfigAt s (Fread.dst c) := by
  obtain ⟨slotEq,wr⟩ := item.returnSlot post regs
  have win := item.room.window.of_space (item.returnedState post).view
  have frame : KeptBytes o.store s.external [(slot w,8)] := store ▸ KeptBytes.store ..
  have dstRead : Readable c.mem (Fread.dst c) 28 := by
    have lo := item.room.destLow
    have hi := item.room.destHigh
    rw [width] at hi
    change (Fread.dst c).toNat + 28 ≤ c.rsp.toNat + 488 at hi
    apply item.room.window.read.sub
    · rw [item.room.window.base]; omega
    · rw [item.room.window.base]; have := item.room.window.low; omega
  have bytes := item.state.timerCompleteBytes item.room item.whole item.ready.entry item.below item.statics
    item.fits item.cursor.prefix.1 item.cursor.prefix.2 post full
  refine ⟨Musl.Stdio.Exit.readableOfSpace (frame.space.trans (item.returnedState post).view) dstRead,?_⟩
  intro off val member
  have bounds : ∀ p ∈ ([(0,4096),(4,11008),(8,32),(12,32),(16,32),(20,32000),(24,4096)] : List (Nat × Nat)), p.1 + 4 ≤ 28 := by decide
  have encoded : ∀ p ∈ ([(0,4096),(4,11008),(8,32),(12,32),(16,32),(20,32000),(24,4096)] : List (Nat × Nat)), ∀ i : Fin 4,
      storedByte ((Spec.Llama2c.header[8+p.1+i.val]?).getD 0).toBitVec 0 =
        storedByte (BitVec.ofNat 32 p.2) i.val := by decide +kernel
  have fit : off + 4 ≤ 28 := bounds _ member
  have enc := headerEncoding (body:=body) (pos:=8+off) (value:=BitVec.ofNat 32 val)
    (Nat.le_trans (by omega : 8+off+4≤36) (by decide +kernel)) (encoded _ member)
  have addr : (Fread.dst c + BitVec.ofNat 64 off).toNat = c.rsp.toNat + (200+off) := by
    rw [dst,BitVec.add_assoc]
    change (c.rsp + (BitVec.ofNat 64 200 + BitVec.ofNat 64 off)).toNat = _
    rw [←BitVec.ofNat_add]
    exact toNat_add_ofNat win.high (by omega)
  apply Eq.trans (frame.load_disj win.injective (by rw [addr]; have := win.high; omega) ?_)
  · apply memLoad_eq_of_memByte (by decide)
    intro i hi
    have bound : i < 4 := hi
    have byte := storedByte_memLoad o.store (Fread.dst c+BitVec.ofNat 64 (off+i)) (n:=8) 0 (by decide)
    rw [bytes (off+i) (by rw [width]; change off+i<28; omega)] at byte
    have eqn := byte.symm.trans (by simpa only [Nat.add_assoc] using enc ⟨i,bound⟩)
    simpa only [BitVec.add_zero,BitVec.ofNat_add,BitVec.add_assoc] using eqn
  · intro r member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨wr.1,.inr (by change (slot w).toNat + 8 ≤ _; rw [slotEq,addr]; omega)⟩

end ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites
