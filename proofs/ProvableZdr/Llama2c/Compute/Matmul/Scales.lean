import ProvableZdr.Llama2c.Compute.Matmul.Products
import ProvableZdr.Llama2c.Musl.Libm.Scratch

namespace ProvableZdr.Llama2c.Compute.Matmul
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.matmul
open Dot (atBlock)
set_option maxRecDepth 16000

variable {img : Image KernelData} {π : Placement} {m : KernelData} {b : Buffers} {r g : Nat}
variable (lookup : img.func "matmul" = some (ir π))
include lookup

/-- The pair of IDIVs produce the binary32 scale offsets in the two respective arrays. -/
theorem scale (p : GroupMem b m) (row : r < b.f.rows) (grp : g < b.f.cols/64)
    (v : Regs) (h : GroupRegs b r g v) (d : DivRegs b r g v) (mx : MxcsrMasked v) :
    ∃ w, StepsLe img 15 (atBlock 25 (b25 π) v m)
        (if g+1 < b.f.cols/64 then atBlock 7 (b7 π) w m else atBlock 26 (b26 π) w m) ∧
      GroupRegs b r (g+1) w ∧ savedControls w = savedControls v := by
  obtain ⟨wLimit,wIndex⟩ := groupIndex b.f row grp
  have dims := shape b.f
  have xLimit : 64*g < 2^31 := by rcases dims with dim|dim <;> rw [dim] at grp <;> omega
  have masks : (Value.get 32 v[39]).extractLsb' 7 6 = 63 := mx
  have gs : (Value.get 64 v[6]).setWidth 32 = 64 := by change (word v 6).setWidth 32 = _; rw [h.si]; rfl
  have sp : Value.get 64 v[4] = b.sp := h.sp
  have ws : Value.get 64 v[13] = b.weightS := h.r13
  have ax : (Value.get 64 v[0]).setWidth 32 = _ := d.ax
  have di : (Value.get 64 v[7]).setWidth 32 = _ := d.di
  have bx : Value.get 64 v[3]+Value.get 64 v[12] = BitVec.ofNat 64 (64*(g+1)) := by
    change word v 3+word v 12 = _; rw [h.bx,h.r12,Nat.mul_add,BitVec.ofNat_add]; rfl
  have bp : Value.get 64 v[5]+Value.get 64 v[12] = BitVec.ofNat 64 (b.f.qGroup r (g+1)) := by
    change word v 5+word v 12 = _; rw [h.bp,h.r12,← addColumn,BitVec.ofNat_add]; rfl
  have wd := div64 wLimit
  have xd := div64 xLimit
  have wi : r*(b.f.cols/64)+g < 2^31 := by omega
  have gi : g < 2^31 := by omega
  have xIndex : 64*g/64 = g := by omega
  have cells := p.groups row grp
  obtain ⟨w,step,post⟩ : ∃ w, (atBlock 25 (b25 π) v m).blockStep img = .next
      (if g+1 < b.f.cols/64 then atBlock 7 (b7 π) w m else atBlock 26 (b26 π) w m) ∧
      GroupRegs b r (g+1) w ∧ savedControls w = savedControls v := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b25_eval]
    extract_lets
    simp only [gs,sp,ws,ax,di,wd.1,wd.2,xd.1,xd.2,masks,cbwSpec,signExtendIndex wi,xIndex,
      signExtendIndex gi,wIndex,scalarOffset,p.scales,p.limit,bx,bp,
      show Readable m (b.sp-72) 8 from p.stack 72 8 (by decide) (by decide),
      show Readable m (b.sp-48) 4 from p.stack 48 4 (by decide) (by decide),cells.2.2.1,cells.2.2.2,
      BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64),loopTest b.f grp,decide_eq_true_eq,↓reduceIte]
    by_cases further : g+1 < b.f.cols/64 <;>
      simp only [further,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup] <;>
      refine ⟨_,rfl,?_⟩
    all_goals exact ⟨⟨h.sp,rfl,rfl,h.si,h.r8,h.r12,h.r13⟩,by scalar_controls v⟩
  exact ⟨w,StepsLe.blockAt lookup step (by decide : max 1 (counts 25).length ≤ 15),post⟩

/-- An entire row's group loop, including all input, weight and scale reads. -/
theorem rowGroups (p : GroupMem b m) (row : r < b.f.rows) (v : Regs)
    (h : GroupRegs b r 0 v) (mx : MxcsrMasked v) :
    ∃ w, StepsLe img (128*(b.f.cols/64)) (atBlock 7 (b7 π) v m) (atBlock 26 (b26 π) w m) ∧
      GroupRegs b r (b.f.cols/64) w ∧ savedControls w = savedControls v := by
  have loop (left : Nat) (positive : 0 < left) (g : Nat) (count : g+left = b.f.cols/64)
      (u : Regs) (regs : GroupRegs b r g u) (masks : MxcsrMasked u) :
      ∃ w, StepsLe img (128*left) (atBlock 7 (b7 π) u m) (atBlock 26 (b26 π) w m) ∧
        GroupRegs b r (b.f.cols/64) w ∧ savedControls w = savedControls u := by
    induction left generalizing g u with
    | zero => omega
    | succ k ih =>
      have grp : g < b.f.cols/64 := by omega
      obtain ⟨t,read,rt,dt,ct⟩ := toScales lookup p row grp u regs masks
      obtain ⟨z,next,rz,cz⟩ := scale lookup p row grp t rt dt (MxcsrMasked.of_saved ct masks)
      have ctrl := cz.trans ct
      cases k with
      | zero =>
        have last : g+1 = b.f.cols/64 := by omega
        rw [ite_eq_right (by omega : ¬g+1 < b.f.cols/64)] at next
        rw [last] at rz
        exact ⟨z,read.trans next,rz,ctrl⟩
      | succ k =>
        have more : g+1 < b.f.cols/64 := by omega
        rw [ite_eq_left more] at next
        obtain ⟨w,rest,reg,fin⟩ := ih (by omega) (g+1) (by omega) z rz (MxcsrMasked.of_saved ctrl masks)
        exact ⟨w,((read.trans next).trans rest).mono (by omega),reg,fin.trans ctrl⟩
  have dims := shape b.f
  exact loop _ (by rcases dims with dim|dim <;> rw [dim] <;> decide) 0 (Nat.zero_add _) v h mx

end ProvableZdr.Llama2c.Compute.Matmul
