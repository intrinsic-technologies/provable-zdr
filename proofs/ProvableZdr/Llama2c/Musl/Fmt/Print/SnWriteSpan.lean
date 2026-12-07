import ProvableZdr.Llama2c.Musl.Fmt.Print.SnWriteAppend

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio

noncomputable def SnSpan.after (which : SnSpan) (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :=
  match which with | .pending => snAt 2 Fn.sn_write.b2 v m s | .fresh => snAt 3 Fn.sn_write.b3 v m s

/-- Run one nonempty copy from the guarded CALL through the cookie update.
The fresh stage carries the bytes deposited by the pending stage. -/
theorem SnState.runSpan {c S co b d q space m v src n old} (which : SnSpan)
    (h : SnInput c S co b d q space) (st : SnState c S co d q space old m)
    (r : SnRegisters c S co v) (source : (src,n)∈snSources c b q) (nz : 0<n)
    (fit : old.length+n≤q+snCount c) (input : which.source v=src)
    (amount : which.amount v=u64 n) (pos : word v 7=d+u64 old.length) (count : word v 3=u64 n)
    (s : List (Frame KernelData)) :
    ∃ w k, StepsLe image (Memcpy.bound n+12) (snAt which.label which.body v m s) (which.after w k s) ∧
      SnState c S co d q space (old++chunk c.mem src n) k ∧ SnRegisters c S co w ∧
      word w 7=d+u64 (old.length+n) ∧ (which=.pending → word w 0=u64 (space-(old.length+n))) := by
  have le := h.fits
  have lim := h.limit
  have nat : (u64 n).toNat=n := Nat.mod_eq_of_lt (by omega)
  have window : CopyWindow m (which.source v) (word v 7) (which.amount v) S := by
    rw [input,pos,amount]
    apply h.copyWindow st.frame
    · rw [nat]; exact source
    · rw [nat]; exact fit
    · rwa [nat]
  obtain ⟨o,path,regs,len,stores,same⟩ := snWriterCopy which r window h.df s
  rw [pos,amount,nat] at stores
  rw [input,pos,amount,nat] at same
  obtain ⟨ptr,cap⟩ := h.cookieKept st.frame.space old.length fit stores
  have area := h.area.ofSpace (st.frame.trans stores).space
  obtain ⟨w,step,keep,next,room⟩ := snWriteAdvance which regs area (ptr.trans st.dest) (cap.trans st.room) (len.trans count) s
  have cost : max 1 (Fn.sn_write.counts (which.label+1)).length≤8 := by cases which <;> decide
  have endpoint := StepsLe.blockAt lookupSnWrite step cost
  have done_ := st.afterSpan which h source fit stores same
  have inc : d+u64 old.length+u64 n=d+u64 (old.length+n) := by simp only [u64,BitVec.ofNat_add,BitVec.add_assoc]
  have dec : u64 (space-old.length)-u64 n=u64 (space-(old.length+n)) := by
    change BitVec.ofNat 64 _-BitVec.ofNat 64 _=_
    rw [BitVec.ofNat_sub_ofNat_of_le _ n (by omega) (by omega)]; congr 1; omega
  refine ⟨w,_,?_,done_,keep,next.trans inc,fun e => (room e).trans dec⟩
  have cost' := path.trans endpoint
  rw [amount,nat] at cost'
  cases which <;> exact cost'.mono (by omega)

end ProvableZdr.Llama2c.Musl.Fmt.Print
