import ProvableZdr.Llama2c.Musl.Fmt.Scan.VfState
import ProvableZdr.Llama2c.Img.Evals437
import ProvableZdr.Llama2c.Img.Evals439

/-! # `vfscanf`: the end of the format and the return -/

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

attribute [local irreducible] X86Proofs.memStore X86Proofs.CFG.Values.select X86Proofs.Lift.RegMap.args

theorem sw_ofNat32 (n : Nat) : (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The format's NUL: from the loop head to the exit with the count. -/
theorem vfEnd {c : VfCall} {B p : BitVec 64} {i e mt : Nat} {gp : BitVec 32} {d : BitVec 8} {s : SF}
    {v : Regs} {m : KernelData} {Bk : Nat} {Q : CFG.Output Value KernelData Reg.count → Prop}
    (pre : VfPre c B p) (h : VfAt c B p 10 i e mt gp d s v m)
    (k : ∀ v' m', VfOut c B p (BitVec.ofNat 32 mt) gp d v' m' → Runs Bk (vfExit v' m') Q) :
    Runs (20 + Bk) (vfHead v m) Q := by
  have hs := h.fr.space
  have e10 : memLoad m (4272247#64 + BitVec.ofNat 64 10) 8 = 0#8 := by
    rw [h.fr.loadIn pre (y := 4272247#64) (n := 11) (by decide) pre.fmtFrame pre.fmtFile pre.fmtAp pre.fmtDst
      (by decide) (by decide)]
    have := pre.fmt.2.2 10 (by rw [scanFormat_eq]; decide)
    rw [this]; simp only [scanFormat_eq]; rfl
  have r10 : Readable m (4272247#64 + BitVec.ofNat 64 10) 1 :=
    readOfSpace hs (pre.fmt.2.1.sub (by decide) (by rw [scanFormat_eq]; decide))
  simp only [BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at e10 r10
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b9_eval]
    scan_simp [h.r12, e10, r10, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  · refine k _ _ ⟨?r4, ?r5, ?df, ?ctl, h.fr⟩
    case r4 => call_norm; rw [h.r4]
    case r5 => call_norm; rw [h.r5, sw_ofNat32]
    case df => call_norm; rw [h.df]
    case ctl => call_norm; rw [← h.ctl]; rfl
  · decide

/-- The exit: the lock flag is clear, so the frame is popped and RAX = RBP. -/
theorem vfExitDone {c : VfCall} {B p : BitVec 64} {r gp : BitVec 32} {d : BitVec 8}
    {v : Regs} {m : KernelData} {Q : CFG.Output Value KernelData Reg.count → Prop}
    (pre : VfPre c B p) (h : VfOut c B p r gp d v m) (hq : ∀ o, VfDone c B p r d o → Q o) :
    Runs 40 (vfExit v m) Q := by
  have hs := h.fr.space
  have fr := pre.frame
  have retv := h.fr.retv pre
  have rret : (memLoad m (B + 632#64) 64).toNat < Memory.userLimit := by rw [retv]; exact pre.ret.2
  apply Runs.mono
  apply Runs.stepK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b22_eval]
    scan_simp [h.r4, h.fr.lock, fr.rdL, Thread.enter_of_func lookupVf, Fn.vfscanf.ir]
    rfl
  apply Runs.doneK lookupVf 20
  · rw [Thread.blockStep_enter lookupVf, Fn.vfscanf.b23_eval]
    scan_simp [h.r4, fr.rdL, h.fr.s3, h.fr.s5, h.fr.s12, h.fr.s13, h.fr.s14, h.fr.s15, rret]
    rfl
  · apply hq
    refine ⟨⟨?qt, ?qr, ?qc⟩, ?qd, ?qv, h.fr.dstv, h.fr.kept⟩
    case qt => rw [retv]
    case qr => call_norm; rw [show Value.get 64 c.args[4] = B + 632#64 from pre.rsp]; bv_omega
    case qc =>
      call_norm; simp only [savedControls, true_and]
      try dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
      have := h.ctl; simp only [savedControls] at this; exact this
    case qd =>
      try dsimp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
      exact h.df
    case qv => call_norm; rw [h.r5]
  all_goals first | decide | omega

end ProvableZdr.Llama2c.Musl.Fmt.Scan
