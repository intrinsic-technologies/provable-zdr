import ProvableZdr.Llama2c.Musl.Fmt.Print.SnWriteChoose
import ProvableZdr.Llama2c.Musl.Fmt.Print.SnWriteSpan

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio

/-- The prologue and the first length test reach the fresh-span test
after copying exactly the old buffer, including the empty-buffer case. -/
theorem SnInput.pendingRun {c S co b d q space} (h : SnInput c S co b d q space) (s : List (Frame KernelData)) :
    ∃ w m, StepsLe image (Memcpy.bound q+36) (snAt 0 Fn.sn_write.b0 c.args c.mem s) (snAt 2 Fn.sn_write.b2 w m s) ∧
      SnState c S co d q space (chunk c.mem b q) m ∧ SnRegisters c S co w ∧ word w 7=d+u64 q ∧ word w 0=u64 (space-q) := by
  have sep : Apart c.mem S 48 (word c.args 7) 232 :=
    (h.stackFile.symm.sub h.stack.low (Nat.le_refl _) (by omega)).symm
  have file := h.file
  obtain ⟨v,enter,r,fp,from_,slots,save⟩ := snWriteEnter h.sp h.stack ⟨file.read,file.write,file.injective⟩ sep s
  rw [h.slot] at r
  have start := h.startState slots save
  let k := snSaved c S
  have view := save.space
  have atFile := h.file.ofSpace view
  have access : FileAccess k (word c.args 7) := ⟨atFile.read,atFile.write,atFile.injective⟩
  have room := h.area.ofSpace view
  have old : word v 6=b := from_.trans h.base
  have len : field k (word c.args 7) 40 64-word v 6=u64 q := by rw [old,h.fieldKept start.frame 40 (by decide),h.pending]
  have fit := h.fits
  have limit := h.limit
  have fitBits : (u64 q).toNat≤(u64 space).toNat := by
    change q%2^64≤space%2^64; rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt limit]; omega
  have dest : memLoad k co 64=d := by simpa only [List.length_nil,BitVec.add_zero] using start.dest
  obtain ⟨x,branch,live,rbx,ptr,source,rax⟩ := snChoosePending r access fp room len start.room dest fitBits s
  have entry := StepsLe.blockAt lookupSnWrite enter (by decide : max 1 (Fn.sn_write.counts 0).length≤12)
  have test := StepsLe.blockAt lookupSnWrite branch (by decide : max 1 (Fn.sn_write.counts 1).length≤12)
  by_cases empty : q=0
  · subst q
    rw [ite_eq_left (by rfl)] at test
    refine ⟨x,k,(entry.trans test).mono (by decide),start,live,?_,?_⟩
    · simpa [u64] using ptr
    · simpa using rax
  · have positive : u64 q≠0 := by
      intro z; have val := congrArg BitVec.toNat z; change q%2^64=0 at val; rw [Nat.mod_eq_of_lt (by omega)] at val; exact empty val
    rw [ite_eq_right positive] at test
    have belongs : (b,q)∈snSources c b q := by simp [snSources]
    obtain ⟨w,m,run,st,regs,at_,left⟩ := start.runSpan .pending h live belongs (by omega) (by simp)
      (source.trans old) rbx (by simpa [u64] using ptr) rbx s
    refine ⟨w,m,((entry.trans test).trans run).mono (by omega),?_,regs,?_,?_⟩
    · exact st
    · simpa using at_
    · simpa using left rfl

end ProvableZdr.Llama2c.Musl.Fmt.Print
