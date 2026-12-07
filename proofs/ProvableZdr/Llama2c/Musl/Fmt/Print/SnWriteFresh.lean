import ProvableZdr.Llama2c.Musl.Fmt.Print.SnWritePending

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio

abbrev snContent (c : Call) (buf : BitVec 64) (q : Nat) :=
  chunk c.mem buf q++chunk c.mem (word c.args 6) (snCount c)

/-- The second test and conditional memcpy append exactly the fresh input.
The zero-length flush still reaches the NUL store. -/
theorem SnInput.freshRun {c S co b d q space m v} (h : SnInput c S co b d q space)
    (st : SnState c S co d q space (chunk c.mem b q) m) (r : SnRegisters c S co v)
    (ptr : word v 7=d+u64 q) (room : word v 0=u64 (space-q)) (s : List (Frame KernelData)) :
    ∃ w k, StepsLe image (Memcpy.bound (snCount c)+20) (snAt 2 Fn.sn_write.b2 v m s) (snAt 3 Fn.sn_write.b3 w k s) ∧
      SnState c S co d q space (snContent c b q) k ∧ SnRegisters c S co w ∧ word w 7=d+u64 (q+snCount c) := by
  have cap := h.fits
  have lim := h.limit
  have nat : (u64 (space-q)).toNat=space-q := Nat.mod_eq_of_lt (by omega)
  have fits : (word c.args 2).toNat≤(u64 (space-q)).toNat := by rw [nat]; change snCount c≤_; omega
  obtain ⟨x,step,regs,bx,ax,dest⟩ := snChooseFresh r room fits s
  have test := StepsLe.blockAt lookupSnWrite step (by decide : max 1 (Fn.sn_write.counts 2).length≤8)
  by_cases z : word c.args 2=0
  · rw [ite_eq_left z] at test
    have empty : snCount c=0 := by unfold snCount; rw [z]; rfl
    refine ⟨x,m,test.mono (by unfold Memcpy.bound; omega),?_,regs,?_⟩
    · simpa only [snContent,empty,chunkZero,List.append_nil] using st
    · simpa [empty] using dest.trans ptr
  · rw [ite_eq_right z] at test
    have size : word c.args 2=u64 (snCount c) := (Scan.ofNat_toNat64 _).symm
    have nz : 0<snCount c := by
      by_cases zero : snCount c=0
      · exact False.elim (z (size.trans (zero ▸ rfl)))
      · omega
    have source : (word c.args 6,snCount c)∈snSources c b q := by simp [snSources]
    obtain ⟨w,k,run,done_,keep,where_,_⟩ := st.runSpan .fresh h regs source nz (by simp only [spanLength, Nat.le_refl])
      regs.fresh (ax.trans size) (by rw [spanLength]; exact dest.trans ptr) (bx.trans size) s
    refine ⟨w,k,(test.trans run).mono (by omega),done_,keep,?_⟩
    simpa only [spanLength] using where_

end ProvableZdr.Llama2c.Musl.Fmt.Print
