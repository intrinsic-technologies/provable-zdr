import ProvableZdr.Llama2c.Compute.Matmul.Memory
import ProvableZdr.Llama2c.Img.Evals37
import ProvableZdr.Llama2c.Img.Evals44

namespace ProvableZdr.Llama2c.Compute.Matmul
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.matmul
open Dot (atBlock)
set_option maxRecDepth 16000

variable {img : Image KernelData} {π : Placement} {m : KernelData} {b : Buffers} {r g : Nat}
variable (lookup : img.func "matmul" = some (ir π))
include lookup

private theorem indices (v : Regs) (h : GroupRegs b r g v) :
    ∃ w, StepsLe img 5 (atBlock 7 (b7 π) v m) (atBlock 8 (b8 π) w m) ∧
      GroupRegs b r g w ∧ DivRegs b r g w ∧ savedControls w = savedControls v := by
  have gs : Value.get 64 v[6] = 64 := h.si
  have branch : ((testFlags ((64 : BitVec 32) &&& 64)).ZF.getD false ||
      ((testFlags ((64 : BitVec 32) &&& 64)).SF.getD false !=
      (testFlags ((64 : BitVec 32) &&& 64)).OF.getD false)) = false := by decide
  obtain ⟨w,step,post⟩ : ∃ w, (atBlock 7 (b7 π) v m).blockStep img = .next (atBlock 8 (b8 π) w m) ∧
      GroupRegs b r g w ∧ DivRegs b r g w ∧ savedControls w = savedControls v := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b7_eval]
    simp only [gs,show (64 : BitVec 64).setWidth 32 = 64 from rfl,branch,Bool.false_eq_true,
      ↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?move,?_⟩
    case move => rfl
    refine ⟨⟨h.sp,h.bx,h.bp,h.si,h.r8,h.r12,h.r13⟩,⟨?_,?_⟩,rfl⟩
    · change (((word v 5).setWidth 32).setWidth 64).setWidth 32 = _
      rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq,h.bp,BitVec.setWidth_ofNat_of_le (by decide)]
    · change (((word v 3).setWidth 32).setWidth 64).setWidth 32 = _
      rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq,h.bx,BitVec.setWidth_ofNat_of_le (by decide)]
  exact ⟨w,StepsLe.blockAt lookup step (by decide : max 1 (counts 7).length ≤ 5),post⟩

private theorem descriptors (p : GroupMem b m) (v : Regs) (h : GroupRegs b r g v) (d : DivRegs b r g v) :
    ∃ w, StepsLe img 6 (atBlock 8 (b8 π) v m) (atBlock 9 (b9 π) w m) ∧
      GroupRegs b r g w ∧ DivRegs b r g w ∧ savedControls w = savedControls v ∧
      word w 10 = b.weightQ ∧ word w 11 = b.inputQ := by
  have sp : Value.get 64 v[4] = b.sp := h.sp
  have br : ((cmpSpec (63 : BitVec 32) 14).CF || (cmpSpec (63 : BitVec 32) 14).ZF) = false := by decide
  obtain ⟨w,step,post⟩ : ∃ w, (atBlock 8 (b8 π) v m).blockStep img = .next (atBlock 9 (b9 π) w m) ∧
      GroupRegs b r g w ∧ DivRegs b r g w ∧ savedControls w = savedControls v ∧
      word w 10 = b.weightQ ∧ word w 11 = b.inputQ := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b8_eval]
    simp only [sp,show Readable m (b.sp-64) 8 from p.stack 64 8 (by decide) (by decide),show Readable m (b.sp-56) 8 from p.stack 56 8 (by decide) (by decide),
      show Readable m (b.sp-44) 4 from p.stack 44 4 (by decide) (by decide),p.pointers.1,p.pointers.2,p.inputDesc,p.weightDesc,p.cutoff,br,
      p.inputPtr,p.weightPtr,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?move,?_⟩
    case move => rfl
    refine ⟨⟨h.sp,h.bx,h.bp,h.si,h.r8,h.r12,h.r13⟩,⟨d.ax,d.di⟩,rfl,rfl,rfl⟩
  exact ⟨w,StepsLe.blockAt lookup step (by decide : max 1 (counts 8).length ≤ 6),post⟩

private theorem products (p : GroupMem b m) (row : r < b.f.rows) (grp : g < b.f.cols/64)
    (v : Regs) (h : GroupRegs b r g v) (d : DivRegs b r g v)
    (weight : word v 10 = b.weightQ) (input : word v 11 = b.inputQ) :
    ∃ w, StepsLe img 85 (atBlock 9 (b9 π) v m) (atBlock 12 (b12 π) w m) ∧
      GroupRegs b r g w ∧ DivRegs b r g w ∧ savedControls w = savedControls v := by
  obtain ⟨w,step,regs,divs,ctrl,zero,wq,xq⟩ : ∃ w,
      (atBlock 9 (b9 π) v m).blockStep img = .next (atBlock 10 (b10 π) w m) ∧
      GroupRegs b r g w ∧ DivRegs b r g w ∧ savedControls w = savedControls v ∧ word w 2 = 0 ∧
      word w 1 = b.weightQ+BitVec.ofNat 64 (b.f.qGroup r g) ∧ word w 9 = b.inputQ+BitVec.ofNat 64 (64*g) := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b9_eval,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?move,?_⟩
    case move => rfl
    refine ⟨⟨h.sp,h.bx,h.bp,h.si,h.r8,h.r12,h.r13⟩,⟨d.ax,d.di⟩,rfl,rfl,?_,?_⟩
    · change word v 10+word v 5 = _; rw [weight,h.bp]
    · change word v 11+word v 3 = _; rw [input,h.bx]
  have cells := p.groups row grp
  obtain ⟨z,dots,_,kept⟩ := Dot.group lookup w zero regs.r8 (by rw [wq]; exact cells.1) (by rw [xq]; exact cells.2.1)
  refine ⟨z,(StepsLe.blockAt lookup step (by decide : max 1 (counts 9).length ≤ 5)).trans dots,
    regs.kept kept.saved kept.si kept.r8,⟨?_,?_⟩,kept.saved.2.2.2.2.2.2.2.trans ctrl⟩
  · exact (congrArg (fun x : Value => (x.get 64).setWidth 32) kept.ax).trans divs.ax
  · exact (congrArg (fun x : Value => (x.get 64).setWidth 32) kept.di).trans divs.di

private theorem reduce (v : Regs) (h : GroupRegs b r g v) (d : DivRegs b r g v) :
    ∃ w, StepsLe img 15 (atBlock 12 (b12 π) v m) (atBlock 24 (b24 π) w m) ∧
      GroupRegs b r g w ∧ DivRegs b r g w ∧ savedControls w = savedControls v := by
  have gs : Value.get 64 v[6] = 64 := h.si
  have br : (cmpSpec ((64 : BitVec 32) &&& 4294967280) 64).ZF = true := by decide
  obtain ⟨w,step,post⟩ : ∃ w, (atBlock 12 (b12 π) v m).blockStep img = .next (atBlock 24 (b24 π) w m) ∧
      GroupRegs b r g w ∧ DivRegs b r g w ∧ savedControls w = savedControls v := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b12_eval]
    simp only [gs,show (64 : BitVec 64).setWidth 32 = 64 from rfl,br,↓reduceIte,
      Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?move,?_⟩
    case move => rfl
    refine ⟨⟨h.sp,h.bx,h.bp,h.si,h.r8,h.r12,h.r13⟩,⟨d.ax,d.di⟩,rfl⟩
  exact ⟨w,StepsLe.blockAt lookup step (by decide : max 1 (counts 12).length ≤ 15),post⟩

private theorem convert (v : Regs) (h : GroupRegs b r g v) (d : DivRegs b r g v) (mx : MxcsrMasked v) :
    ∃ w, StepsLe img 2 (atBlock 24 (b24 π) v m) (atBlock 25 (b25 π) w m) ∧
      GroupRegs b r g w ∧ DivRegs b r g w ∧ savedControls w = savedControls v := by
  have masks : (Value.get 32 v[39]).extractLsb' 7 6 = 63 := mx
  obtain ⟨w,step,post⟩ : ∃ w, (atBlock 24 (b24 π) v m).blockStep img = .next (atBlock 25 (b25 π) w m) ∧
      GroupRegs b r g w ∧ DivRegs b r g w ∧ savedControls w = savedControls v := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b24_eval]
    extract_lets
    simp only [masks,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?move,?_⟩
    case move => rfl
    refine ⟨⟨h.sp,h.bx,h.bp,h.si,h.r8,h.r12,h.r13⟩,⟨d.ax,d.di⟩,savedControls_mxOr rfl rfl⟩
  exact ⟨w,StepsLe.blockAt lookup step (by decide : max 1 (counts 24).length ≤ 2),post⟩

/-- The GS=64 path reduces exactly four vector pairs, skipping both scalar remainder branches. -/
theorem toScales (p : GroupMem b m) (row : r < b.f.rows) (grp : g < b.f.cols/64)
    (v : Regs) (h : GroupRegs b r g v) (mx : MxcsrMasked v) :
    ∃ w, StepsLe img 113 (atBlock 7 (b7 π) v m) (atBlock 25 (b25 π) w m) ∧
      GroupRegs b r g w ∧ DivRegs b r g w ∧ savedControls w = savedControls v := by
  obtain ⟨a,s1,r1,d1,c1⟩ := indices lookup (m := m) v h
  obtain ⟨t,s2,r2,d2,c2,weight,input⟩ := descriptors lookup p a r1 d1
  obtain ⟨u,s3,r3,d3,c3⟩ := products lookup p row grp t r2 d2 weight input
  obtain ⟨y,s4,r4,d4,c4⟩ := reduce lookup (m := m) u r3 d3
  have ctrl := c4.trans (c3.trans (c2.trans c1))
  obtain ⟨z,s5,r5,d5,c5⟩ := convert lookup (m := m) y r4 d4 (MxcsrMasked.of_saved ctrl mx)
  exact ⟨z,(((s1.trans s2).trans s3).trans s4).trans s5,r5,d5,c5.trans ctrl⟩

end ProvableZdr.Llama2c.Compute.Matmul
