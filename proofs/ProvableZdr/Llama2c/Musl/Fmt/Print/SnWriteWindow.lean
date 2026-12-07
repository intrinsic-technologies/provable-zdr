import ProvableZdr.Llama2c.Musl.Fmt.Print.SnWriteLayout

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

open Stdio

/-- A callback may issue either memcpy after any earlier bounded stack,
cookie and output writes. The positive length identifies an actual CALL. -/
theorem SnInput.copyWindow {c S co b d q space m src len} (h : SnInput c S co b d q space)
    (writes : KeptBytes c.mem m (snWrites c S co d q)) (source : (src,len.toNat)∈snSources c b q)
    (i : Nat) (fit : i+len.toNat≤q+snCount c) (nz : 0<len.toNat) :
    CopyWindow m src (d+u64 i) len S := by
  have bounds : i+len.toNat≤snCapacity c q := by unfold snCapacity; omega
  have out := h.output.sub i len.toNat bounds nz
  have addr := toNat_add_ofNat h.output.low (by omega : i<snCapacity c q)
  have sep := h.sourceAway _ source (d,snCapacity c q) (by simp [snWrites])
  have sstack := h.sourceAway _ source (S,48) (by simp [snWrites])
  have target := h.stackDst.sub h.output.low (by change d.toNat≤(d+u64 i).toNat; rw [addr]; omega)
    (by change (d+u64 i).toNat+len.toNat≤d.toNat+_; rw [addr]; omega)
  have base : CopyWindow c.mem src (d+u64 i) len S := by
    refine ⟨out.injective,h.text _ source,out.write,?_,h.stack.rd0L rfl (by decide),h.stack.wr0L rfl (by decide),?_,?_⟩
    · exact sep.sub h.output.low (by change d.toNat≤(d+u64 i).toNat; rw [addr]; omega)
        (by change (d+u64 i).toNat+len.toNat≤d.toNat+_; rw [addr]; omega)
    · exact (target.symm.sub h.stack.low (Nat.le_refl _) (by omega)).symm
    · apply Apart.symm
      apply sstack.sub (by have := h.stack.low; change S.toNat+48≤_; omega) (Nat.le_refl _)
      dsimp; omega
  exact base.move writes

/-- Extend the footprint through a memcpy and its two cookie stores.
No store here can overwrite the saved registers. -/
theorem SnInput.copyFootprint {c S co b d q space m k t len} (h : SnInput c S co b d q space)
    (i : Nat) (fit : i+len≤q+snCount c) (stored : KeptBytes m k [(S,8),(d+u64 i,len)])
    (cookie : KeptBytes k t [(co,16)]) : KeptBytes m t (snCopyWrites c S co d q) := by
  have inside : i<snCapacity c q := by unfold snCapacity; omega
  have addr := toNat_add_ofNat h.output.low inside
  have stackLow := h.stack.low
  have foot : KeptBytes m k (snCopyWrites c S co d q) := by
    apply (KeptBytes.refl m _).absorb stored
    intro w hw
    rcases List.mem_cons.mp hw with rfl|tail_
    · exact ⟨(S,8),by simp [snCopyWrites],Nat.le_refl _,Nat.le_refl _,by dsimp; omega⟩
    · obtain rfl := List.mem_singleton.mp tail_
      refine ⟨(d,snCapacity c q),by simp [snCopyWrites],?_,?_,h.output.low⟩
      all_goals dsimp only [Prod.fst,Prod.snd]; rw [addr] <;> (try unfold snCapacity) <;> omega
  exact foot.extend cookie (a:=co) (n:=16) (by simp [snCopyWrites]) (Nat.le_refl _) (Nat.le_refl _) h.area.low

theorem SnInput.accumulate {c S co b d q n m k} (h : SnInput c S co b d q n)
    (old : KeptBytes c.mem m (snWrites c S co d q)) (new_ : KeptBytes m k (snCopyWrites c S co d q)) :
    KeptBytes c.mem k (snWrites c S co d q) := by
  apply old.absorb new_
  intro w hw
  simp only [snCopyWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact ⟨(S,48),by simp [snWrites],Nat.le_refl _,by dsimp; omega,by have := h.stack.low; dsimp; omega⟩
  · exact ⟨(co,16),by simp [snWrites],Nat.le_refl _,Nat.le_refl _,h.area.low⟩
  · exact ⟨(d,snCapacity c q),by simp [snWrites],Nat.le_refl _,Nat.le_refl _,h.output.low⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
