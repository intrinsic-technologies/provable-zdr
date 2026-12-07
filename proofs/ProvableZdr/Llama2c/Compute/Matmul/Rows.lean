import ProvableZdr.Llama2c.Compute.Matmul.RowMemory
import ProvableZdr.Llama2c.Compute.Matmul.Scales
import ProvableZdr.Llama2c.Img.Evals46

namespace ProvableZdr.Llama2c.Compute.Matmul
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.matmul
open Dot (atBlock)
set_option maxRecDepth 16000

structure RowRegs (b : Buffers) (out : BitVec 64) (r : Nat) (v : Regs) : Prop where
  sp : word v 4 = b.sp
  si : word v 6 = 64
  r8 : word v 8 = 64
  r12 : word v 12 = 64
  r13 : word v 13 = b.weightS
  dest : word v 1 = outputAt out r
  weightOffset : word v 9 = BitVec.ofNat 64 (r*b.f.cols)

structure Slots (b : Buffers) (out : BitVec 64) (r : Nat) (m : KernelData) : Prop where
  dest : memLoad m (b.sp-40) 64 = outputAt out r
  weightOffset : memLoad m (b.sp-32) 64 = BitVec.ofNat 64 (r*b.f.cols)

variable {img : Image KernelData} {π : Placement} {m₀ m : KernelData} {b : Buffers} {out : BitVec 64} {r : Nat}
variable (lookup : img.func "matmul" = some (ir π)) (p : RowPre img.code b out m₀)
include lookup p

private theorem start (frame : RowFrame b out m₀ m) (v : Regs) (h : RowRegs b out r v) :
    ∃ w m', StepsLe img 7 (atBlock 6 (b6 π) v m) (atBlock 7 (b7 π) w m') ∧
      GroupRegs b r 0 w ∧ RowFrame b out m₀ m' ∧ Slots b out r m' ∧ savedControls w = savedControls v := by
  let dst := outputAt out r
  let idx := BitVec.ofNat 64 (r*b.f.cols)
  let m₁ := memStore m (b.sp-40) dst
  let m₂ := memStore m₁ (b.sp-32) idx
  have f₁ : RowFrame b out m₀ m₁ := p.storeLocal (off := 40) frame dst (by decide) (by decide)
  have f₂ : RowFrame b out m₀ m₂ := p.storeLocal (off := 32) f₁ idx (by decide) (by decide)
  have writeDst : Writable img.code m (b.sp-40) 8 := frame.writable (p.scratchW (off := 40) (by decide) (by decide))
  have writeIdx : Writable img.code m₁ (b.sp-32) 8 := f₁.writable (p.scratchW (off := 32) (by decide) (by decide))
  have dstLoad : memLoad m₁ (b.sp-40) 64 = dst := memLoad_memStore_kernel img.code m _ (by decide) (by decide) dst writeDst
  have idxLoad : memLoad m₂ (b.sp-32) 64 = idx := memLoad_memStore_kernel img.code m₁ _ (by decide) (by decide) idx writeIdx
  have apart : NumDisjoint (b.sp-40,8) (b.sp-32,8) := by
    have bot := p.bottom
    have lo : (b.sp-40).toNat = b.sp.toNat-40 := p.slotNat (off := 40) (by decide)
    have hi : (b.sp-32).toNat = b.sp.toNat-32 := p.slotNat (off := 32) (by decide)
    apply Or.inl; change (b.sp-40).toNat+8 ≤ (b.sp-32).toNat; omega
  have keep : memLoad m₂ (b.sp-40) 64 = dst :=
    (load_store_apart p.injective f₁.space writeDst.1 writeIdx.1 apart).trans dstLoad
  have sp : Value.get 64 v[4] = b.sp := h.sp
  have off : Value.get 64 v[9] = idx := h.weightOffset
  have whereTo : Value.get 64 v[1] = dst := h.dest
  obtain ⟨w,step,regs,ctrl⟩ : ∃ w, (atBlock 6 (b6 π) v m).blockStep img = .next (atBlock 7 (b7 π) w m₂) ∧
      GroupRegs b r 0 w ∧ savedControls w = savedControls v := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b6_eval]
    dsimp only
    simp only [sp,whereTo,off,writeDst,show Writable img.code (memStore m (b.sp-40) dst) (b.sp-32) 8 from writeIdx,
      ↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨_,rfl,⟨h.sp,rfl,?_,h.si,h.r8,h.r12,h.r13⟩,rfl⟩
    change idx = BitVec.ofNat 64 (r*b.f.cols + 64*0)
    simp [idx]
  exact ⟨w,m₂,StepsLe.blockAt lookup step (by decide : max 1 (counts 6).length ≤ 7),regs,f₂,⟨keep,idxLoad⟩,ctrl⟩

omit lookup p in
private theorem continueRows (out : BitVec 64) (b : Buffers) {r : Nat} (row : r < b.f.rows) :
    outputAt out b.f.rows ≠ outputAt out (r+1) ↔ r+1 < b.f.rows := by
  have maxRows := rowLimit b.f
  constructor
  · intro ne
    by_cases more : r+1 < b.f.rows
    · exact more
    · exact False.elim (ne (congrArg (outputAt out) (by omega)))
  · intro more eq
    have same := (BitVec.add_right_inj out).mp eq
    have n := congrArg BitVec.toNat same
    simp only [BitVec.toNat_ofNat] at n
    omega

private theorem finish (row : r < b.f.rows) (frame : RowFrame b out m₀ m) (v : Regs)
    (h : GroupRegs b r (b.f.cols/64) v) (slots : Slots b out r m) :
    ∃ w m', StepsLe img 8 (atBlock 26 (b26 π) v m)
        (if r+1 < b.f.rows then atBlock 6 (b6 π) w m' else atBlock 27 (b27 π) w m') ∧
      RowRegs b out (r+1) w ∧ RowFrame b out m₀ m' ∧ savedControls w = savedControls v := by
  let x := movsStoreSpec 32 (Value.get 128 v[25])
  let m' := memStore m (outputAt out r) x
  have f' : RowFrame b out m₀ m' := p.storeResult frame x row
  have stride : memLoad m (b.sp-16) 64 = BitVec.ofNat 64 b.f.cols :=
    (p.fixed (off := 16) frame (by decide) (by decide) (by decide)).trans p.stride
  have ending : memLoad m' (b.sp-24) 64 = outputAt out b.f.rows :=
    (p.fixed (off := 24) f' (by decide) (by decide) (by decide)).trans p.ending
  have sp : Value.get 64 v[4] = b.sp := h.sp
  have wr : Writable img.code m (outputAt out r) 4 :=
    frame.writable ((show Forward.Fits (4*r) 4 (4*b.f.rows) from ⟨by decide,by omega⟩).write p.dst)
  have nextOut : outputAt out r + 4 = outputAt out (r+1) := by
    unfold outputAt
    rw [Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  have ix : BitVec.ofNat 64 (r*b.f.cols)+BitVec.ofNat 64 b.f.cols = BitVec.ofNat 64 ((r+1)*b.f.cols) := by
    rw [Nat.add_mul,Nat.one_mul,BitVec.ofNat_add]
  have br : ((!(cmpSpec (outputAt out b.f.rows) (outputAt out (r+1))).ZF) = true) ↔ r+1 < b.f.rows := by
    rw [cmpSpec_ZF,Bool.not_eq_true',beq_eq_false_iff_ne]; exact continueRows out b row
  obtain ⟨w,step,regs,ctrl⟩ : ∃ w, (atBlock 26 (b26 π) v m).blockStep img = .next
      (if r+1 < b.f.rows then atBlock 6 (b6 π) w m' else atBlock 27 (b27 π) w m') ∧
      RowRegs b out (r+1) w ∧ savedControls w = savedControls v := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b26_eval]
    dsimp only
    simp only [sp,slots.dest,slots.weightOffset,stride,nextOut,ix,wr,
      show Readable m (b.sp-40) 8 from frame.readable (p.groups.stack 40 8 (by decide) (by decide)),
      show Readable m (b.sp-32) 8 from frame.readable (p.groups.stack 32 8 (by decide) (by decide)),
      show Readable m (b.sp-16) 8 from frame.readable (p.groups.stack 16 8 (by decide) (by decide)),
      show Readable (memStore m (outputAt out r) (movsStoreSpec 32 (Value.get 128 v[25]))) (b.sp-24) 8 from
        f'.readable (p.groups.stack 24 8 (by decide) (by decide)),
      show memLoad (memStore m (outputAt out r) (movsStoreSpec 32 (Value.get 128 v[25]))) (b.sp-24) 64 = _ from ending,
      propext br,↓reduceIte]
    by_cases more : r+1 < b.f.rows <;> simp only [more,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup] <;>
      exact ⟨_,rfl,⟨h.sp,h.si,h.r8,h.r12,h.r13,rfl,rfl⟩,rfl⟩
  exact ⟨w,m',StepsLe.blockAt lookup step (by decide : max 1 (counts 26).length ≤ 8),regs,f',ctrl⟩

def perRow (b : Buffers) := 7+128*(b.f.cols/64)+8

/-- From the first row entry to the epilogue for all release weight matrices. The only
non-stack output is one binary32 accumulator for each row. -/
theorem rows (v : Regs) (h : RowRegs b out 0 v) (mx : MxcsrMasked v) :
    ∃ w m', StepsLe img (perRow b * b.f.rows) (atBlock 6 (b6 π) v m₀) (atBlock 27 (b27 π) w m') ∧
      RowFrame b out m₀ m' ∧ word w 4 = b.sp ∧ savedControls w = savedControls v := by
  have loop (left : Nat) (pos : 0 < left) (r : Nat) (count : r+left=b.f.rows)
      (u : Regs) (m : KernelData) (frame : RowFrame b out m₀ m) (regs : RowRegs b out r u) (masks : MxcsrMasked u) :
      ∃ w m', StepsLe img (perRow b * left) (atBlock 6 (b6 π) u m) (atBlock 27 (b27 π) w m') ∧
        RowFrame b out m₀ m' ∧ word w 4 = b.sp ∧ savedControls w = savedControls u := by
    induction left generalizing r u m with
    | zero => omega
    | succ k ih =>
      have row : r < b.f.rows := by omega
      obtain ⟨a,m₁,s1,r1,f1,slots,c1⟩ := start lookup p frame u regs
      obtain ⟨y,s2,r2,c2⟩ := rowGroups lookup (p.groupMem f1) row a r1 (MxcsrMasked.of_saved c1 masks)
      obtain ⟨z,m₂,s3,r3,f3,c3⟩ := finish lookup p row f1 y r2 slots
      have ctrl := c3.trans (c2.trans c1)
      cases k with
      | zero =>
        rw [ite_eq_right (by omega : ¬r+1 < b.f.rows)] at s3
        exact ⟨z,m₂,((s1.trans s2).trans s3).mono (by simp [perRow]),f3,r3.sp,ctrl⟩
      | succ k =>
        rw [ite_eq_left (by omega : r+1 < b.f.rows)] at s3
        obtain ⟨w,m',done,fw,sw,cw⟩ := ih (by omega) (r+1) (by omega) z m₂ f3 r3 (MxcsrMasked.of_saved ctrl masks)
        refine ⟨w,m',(((s1.trans s2).trans s3).trans done).mono ?_,fw,sw,cw.trans ctrl⟩
        rw [Nat.mul_succ (perRow b) (k+1)]
        change perRow b + perRow b*(k+1) ≤ _; omega
  have pos : 0 < b.f.rows := by cases b.f <;> decide
  exact loop _ pos 0 (Nat.zero_add _) v m₀ (KeptBytes.refl ..) h mx

end ProvableZdr.Llama2c.Compute.Matmul
