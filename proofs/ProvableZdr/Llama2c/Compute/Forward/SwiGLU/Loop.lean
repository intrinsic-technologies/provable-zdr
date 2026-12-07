import ProvableZdr.Llama2c.Compute.Forward.SwiGLU.Call

namespace ProvableZdr.Llama2c.Compute.Forward.SwiGLU
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)

set_option maxRecDepth 16000
set_option maxHeartbeats 800000

variable {img : Image KernelData} {π πe : Placement} (lookup : img.func "forward" = some (ir π))
include lookup

private theorem update {v : Regs} {m} (mx : MxcsrMasked v) (constant : Readable m (word v 4+24) 4)
    (spill : Readable m (word v 4+8) 4) (gate : Readable m (word v 5-4) 4)
    (wr : Writable img.code m (word v 15-4) 4) :
    ∃ w n, StepsLe img 14 (atBlock 136 (b136 π) v m)
      (if word v 15 = word v 3 then atBlock 137 (b137 π) w n else atBlock 135 (b135 π) w n) ∧
      Keep v w ∧ KeptBytes m n [(word v 15-4,4)] := by
  have move : ∃ w n, (atBlock 136 (b136 π) v m).blockStep img = .next
      (if word v 15 = word v 3 then atBlock 137 (b137 π) w n else atBlock 135 (b135 π) w n) ∧
      Keep v w ∧ KeptBytes m n [(word v 15-4,4)] := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b136_eval]
    extract_lets
    simp only [word] at constant spill gate wr
    change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
    simp only [word,constant,spill,gate,wr,mx,↓reduceIte,cmpSpec_ZF,Bool.not_eq_true',beq_eq_false_iff_ne]
    by_cases eq : Value.get 64 v[15] = Value.get 64 v[3]
    all_goals
      simp only [eq,ne_eq,not_true_eq_false,not_false_eq_true,↓reduceIte,
        Thread.transfer_jump_local,Thread.enter_of_func lookup]
      refine ⟨?_,?_,?go,?_,?_⟩
      case go => rfl
      · exact by scalar_keep_regs v
      · first | exact KeptBytes.store .. | (rw [← eq]; exact KeptBytes.store ..)
  obtain ⟨w,n,go,rest⟩ := move
  exact ⟨w,n,StepsLe.blockAt lookup go (by decide : max 1 (counts 136).length ≤ 14),rest⟩

def cell (base : BitVec 64) (i : Nat) := base + BitVec.ofNat 64 (4*i)

omit lookup in
private theorem nextCell (base : BitVec 64) (i : Nat) : cell base i+4 = cell base (i+1) := by
  simp [cell,Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]

structure Cursor (v₀ v : Regs) (i : Nat) : Prop where
  sp : word v 4 = word v₀ 4
  stop : word v 3 = word v₀ 3
  first : word v 15 = cell (word v₀ 15) i
  gate : word v 5 = cell (word v₀ 5) i
  r12 : word v 12 = word v₀ 12
  r13 : word v 13 = word v₀ 13
  r14 : word v 14 = word v₀ 14
  controls : savedControls v = savedControls v₀

omit lookup in
private theorem Cursor.advanced {v₀ v a w i} (r : Cursor v₀ v i) (sp : word a 4 = word v 4)
    (move : Advanced v a) (h : Keep a w) : Cursor v₀ w (i+1) := by
  obtain ⟨bx,s,bp,r12,r13,r14,r15,ctrl⟩ := h
  refine ⟨(congrArg (Value.get 64) s).trans (sp.trans r.sp),
    (congrArg (Value.get 64) bx).trans (move.stop.trans r.stop),?_,?_,
    (congrArg (Value.get 64) r12).trans (move.r12.trans r.r12),
    (congrArg (Value.get 64) r13).trans (move.r13.trans r.r13),
    (congrArg (Value.get 64) r14).trans (move.r14.trans r.r14),ctrl.trans (move.controls.trans r.controls)⟩
  · change (Value.get 64 w[15]) = _
    rw [r15]; change word a 15 = _; rw [move.input,r.first,nextCell]
  · change (Value.get 64 w[5]) = _
    rw [bp]; change word a 5 = _; rw [move.gate,r.gate,nextCell]

def writes (v : Regs) : List Range :=
  [(word v 4+8,4),(word v 4-8,8),(word v 4-8-4,4),(word v 15,44032)]

/-- Execute all 11,008 release hidden cells. Each iteration includes expf's real
    return and the product with the gate. Only the first hidden vector and three
    stack slots can change. -/
theorem run (look : Musl.Libm.Expf.Lookups img πe) {v : Regs} {m}
    (s : CallSpace img.code π πe m (word v 4)) (mx : MxcsrMasked v)
    (constant : Readable m (word v 4+24) 4) (spill : Readable m (word v 4+8) 4)
    (first : Readable m (word v 15) 44032) (gate : Readable m (word v 5) 44032)
    (wr : Writable img.code m (word v 15) 44032) (stop : word v 3 = cell (word v 15) 11008) :
    ∃ w n, StepsLe img (68*11008) (atBlock 135 (b135 π) v m) (atBlock 137 (b137 π) w n) ∧
      Cursor v w 11008 ∧ KeptBytes m n (writes v) := by
  have loop (remaining i : Nat) (positive : 0 < remaining) (total : i+remaining = 11008)
      (u : Regs) (k : KernelData) (r : Cursor v u i) (fr : KeptBytes m k (writes v)) :
      ∃ w n, StepsLe img (68*remaining) (atBlock 135 (b135 π) u k) (atBlock 137 (b137 π) w n) ∧
        Cursor v w 11008 ∧ KeptBytes m n (writes v) := by
    induction remaining generalizing i u k with
    | zero => omega
    | succ j ih =>
      have fit : Fits (4*i) 4 44032 := ⟨by decide,by omega⟩
      obtain ⟨a,n,go,sp,adv,stores⟩ := call lookup look (r.sp.symm ▸ s.kept fr)
        (by rw [r.first]; exact fr.readable (fit.read first)) (MxcsrMasked.of_saved r.controls mx)
      rw [r.sp] at stores
      have current : KeptBytes m n (writes v) := fr.absorb stores (by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨_,by simp [writes],Nat.le_refl _,Nat.le_refl _,s.spill.1⟩
        · exact ⟨_,by simp [writes],Nat.le_refl _,Nat.le_refl _,s.retWrite.1⟩
        · exact ⟨_,by simp [writes],Nat.le_refl _,Nat.le_refl _,s.scratch.1⟩)
      have asp := sp.trans r.sp
      have af : word a 15-4 = cell (word v 15) i := by rw [adv.input,BitVec.add_sub_cancel,r.first]
      have ag : word a 5-4 = cell (word v 5) i := by rw [adv.gate,BitVec.add_sub_cancel,r.gate]
      obtain ⟨b,last,back,kept,store⟩ := update lookup
        (MxcsrMasked.of_saved (adv.controls.trans r.controls) mx)
        (by rw [asp]; exact current.readable constant) (by rw [asp]; exact current.readable spill)
        (by rw [ag]; exact current.readable (fit.read gate)) (by rw [af]; exact current.writable (fit.write wr))
      rw [af] at store
      have addr : (cell (word v 15) i).toNat = (word v 15).toNat + 4*i :=
        toNat_add_ofNat wr.1 (by omega)
      have next := current.extend store (show (word v 15,44032) ∈ writes v by simp [writes])
        (by rw [addr]; omega) (by rw [addr]; omega) wr.1
      have cursor := r.advanced sp adv kept
      rw [adv.input,r.first,nextCell,adv.stop,r.stop,stop] at back
      cases j with
      | zero =>
        have eq : i+1=11008 := by omega
        rw [eq,ite_eq_left rfl] at back
        exact ⟨b,last,(go.trans back).mono (by decide),eq ▸ cursor,next⟩
      | succ j =>
        have ne : cell (word v 15) (i+1) ≠ cell (word v 15) 11008 := by
          intro h
          have h' := congrArg BitVec.toNat ((BitVec.add_right_inj (word v 15)).mp h)
          simp only [BitVec.toNat_ofNat] at h'; omega
        rw [ite_eq_right ne] at back
        obtain ⟨w,k',rest,result⟩ := ih (i+1) (by omega) (by omega) b last cursor next
        exact ⟨w,k',((go.trans back).trans rest).mono (by omega),result⟩
  exact loop 11008 0 (by decide) rfl v m (by
    refine ⟨rfl,rfl,?_,?_,rfl,rfl,rfl,rfl⟩ <;> simp [cell]) (KeptBytes.refl ..)

end ProvableZdr.Llama2c.Compute.Forward.SwiGLU
