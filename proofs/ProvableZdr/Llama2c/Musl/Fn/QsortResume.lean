import ProvableZdr.Llama2c.Musl.Fn.QsortLoopFrame
import ProvableZdr.Llama2c.Musl.Fn.QsortMasks

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

/-- Loop state carried in callee-saved registers across both types of repair.
The volatile head and rank have separate stack spills. -/
structure BuildRegs (t : Header) (mask : Nat) (v : Regs) : Prop where
  sp : word v 4=t.sp
  high : word v 5=cell t.base 31999
  lowMask : word v 3=BitVec.ofNat 64 mask
  highMask : word v 13=0
  width : word v 14=16
  lp : word v 15=t.sp+64

theorem Live.buildRegs {t u mask v} (h : Live t u mask v) : BuildRegs t mask v :=
  ⟨h.sp,h.high,h.lowMask,h.highMask,h.width,h.lp⟩

theorem BuildRegs.kept {t mask v w} (h : BuildRegs t mask v) (regs : CalleeSavedKept v w)
    (sp : word w 4=t.sp) : BuildRegs t mask w := by
  obtain ⟨rbx,rbp,_,r13,r14,r15,_⟩ := regs
  exact ⟨sp,rbp.trans h.high,rbx.trans h.lowMask,r13.trans h.highMask,r14.trans h.width,r15.trans h.lp⟩

theorem siftReturnRegs {t u mask v w z keys o} (live : Live t u mask v)
    (args : SiftDispatch t u keys v w z) (ret : (siftChild t u keys w z).Returns o) :
    BuildRegs t mask o.values ∧ word o.values 12=word v 12 ∧ savedControls o.values=savedControls v := by
  have saved := args.saved.trans ret.2.2
  have rsp : word o.values 4=word w 4+8 := ret.2.1
  rw [args.sp,BitVec.sub_add_cancel] at rsp
  exact ⟨live.buildRegs.kept saved rsp,saved.2.2.1,saved.2.2.2.2.2.2⟩

local macro "local_jump" : tactic => `(tactic|
  simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__qsort_r.ir,
    Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some])

theorem reloadSingle {t u mask v m} (s : List (Frame KernelData))
    (regs : BuildRegs t mask v) (spill : Spills t u m) :
    ∃ w, (block 5 Fn.__qsort_r.b5 v m s).blockStep image = .next (block 14 Fn.__qsort_r.b14 w m s) ∧
      Live t u mask w ∧ word w 12=word v 12 ∧ w[22]=v[22] ∧ savedControls w=savedControls v := by
  have sp : v[4].get 64=t.sp := regs.sp
  rw [Thread.blockStep_enter lookup,Fn.__qsort_r.b5_eval]
  simp only [sp,spill.rankRead,spill.headRead,spill.rank,spill.head,↓reduceIte]
  local_jump
  refine ⟨_,rfl,⟨regs.sp,rfl,regs.high,regs.lowMask,regs.highMask,?_,regs.width,regs.lp⟩,rfl,rfl,rfl⟩
  change ((BitVec.ofNat 32 u.rank).setWidth 64).setWidth 32=_
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]

theorem nextHead {u q : Tree} (base : BitVec 64) (next : q.endIdx=u.endIdx+1) :
    cell base u.root+16 = cell base q.root := by
  have eq : q.root=u.root+1 := by
    have := u.root_inside; unfold Tree.root at *; omega
  rw [eq]; simp only [cell,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]; rfl

theorem advanceHead {t q mask v m} (s : List (Frame KernelData)) (regs : BuildRegs t mask v)
    (head : word v 7+16=cell t.base q.root) (rank : (word v 10).setWidth 32=BitVec.ofNat 32 q.rank) :
    ∃ w, (block 8 Fn.__qsort_r.b8 v m s).blockStep image = .next (block 9 Fn.__qsort_r.b9 w m s) ∧
      Live t q mask w ∧ w[22]=v[22] ∧ savedControls w=savedControls v := by
  rw [Thread.blockStep_enter lookup,Fn.__qsort_r.b8_eval]
  local_jump
  refine ⟨_,rfl,⟨regs.sp,?_,regs.high,regs.lowMask,regs.highMask,rank,regs.width,regs.lp⟩,rfl,rfl⟩
  change word v 7+word v 14=_; rw [regs.width,head]

/-- The paired branch reloads the spilled root after sift, joins its two
trees, and advances exactly one record before retesting the head. -/
theorem reloadPair {t u earlier mask v m} (s : List (Frame KernelData)) (regs : BuildRegs t mask v)
    (spill : Spills t u m) (sh : Shape u earlier mask) (pair : HMod.hMod mask 4=3) (room : u.endIdx<32000) :
    ∃ prev rest w, earlier=prev::rest ∧
      let q := merged u prev
      Shape q rest (mask/4+1) ∧ q.left=prev ∧ q.right=u ∧ q.endIdx=u.endIdx+1 ∧
      StepsLe image 10 (block 17 Fn.__qsort_r.b17 v m s) (block 9 Fn.__qsort_r.b9 w m s) ∧
      Live t q (mask/4+1) w ∧ w[22]=v[22] ∧ savedControls w=savedControls v := by
  obtain ⟨prev,rest,eq,left,right,end_,shape⟩ := mergePair sh pair room
  let q := merged u prev
  have sp : v[4].get 64=t.sp := regs.sp
  have lo : v[3].get 64=BitVec.ofNat 64 mask := regs.lowMask
  have hi : v[13].get 64=0 := regs.highMask
  have mergedRank : BitVec.ofNat 32 u.rank+2=BitVec.ofNat 32 q.rank := (BitVec.ofNat_add ..).symm
  have first : ∃ x, (block 17 Fn.__qsort_r.b17 v m s).blockStep image = .next (block 8 Fn.__qsort_r.b8 x m s) ∧
      BuildRegs t (mask/4+1) x ∧ (word x 10).setWidth 32=BitVec.ofNat 32 q.rank ∧
      word x 7=cell t.base u.root ∧ x[22]=v[22] ∧ savedControls x=savedControls v := by
    rw [Thread.blockStep_enter lookup,Fn.__qsort_r.b17_eval]
    simp only [sp,spill.rankRead,spill.headRead,spill.head,spill.rank,hi,lo,mergeLow sh pair room,↓reduceIte]
    local_jump
    refine ⟨_,rfl,⟨regs.sp,regs.high,rfl,rfl,regs.width,regs.lp⟩,?_,rfl,rfl,rfl⟩
    change (BitVec.setWidth 64 (BitVec.ofNat 32 u.rank+2)).setWidth 32=_
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq,mergedRank]
  obtain ⟨x,jump,build,rank,head,df,ctrl⟩ := first
  obtain ⟨w,step,live,wd,wc⟩ := advanceHead s build (head ▸ nextHead t.base end_) rank
  exact ⟨prev,rest,w,eq,shape,left,right,end_,
    (StepsLe.blockAt lookup jump (by decide : max 1 (Fn.__qsort_r.counts 17).length ≤ 9)).trans
      (StepsLe.blockAt lookup step (by decide : max 1 (Fn.__qsort_r.counts 8).length ≤ 1)),
    live,wd.trans df,wc.trans ctrl⟩

end ProvableZdr.Llama2c.Qsort
