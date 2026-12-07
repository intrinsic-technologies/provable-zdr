import ProvableZdr.Llama2c.Compute.Forward.VectorLoops
import ProvableZdr.Llama2c.Img.Evals67
import ProvableZdr.Llama2c.Img.Evals69

namespace ProvableZdr.Llama2c.Compute.Forward.WeightedSum

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)

set_option maxRecDepth 16000
set_option maxHeartbeats 800000

def cursor (base : BitVec 64) (stride j : Nat) := base + BitVec.ofNat 64 (stride*j)

private theorem cursor_succ (base : BitVec 64) (stride j : Nat) :
    cursor base stride (j+1) = cursor base stride j + BitVec.ofNat 64 stride := by
  simp [cursor,Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]

/-- Registers live across the time loop, relative to the start of this attention head. -/
structure Row (v₀ v : Regs) (j : Nat) : Prop where
  source : word v 0 = cursor (word v₀ 0) 16384 j
  out : word v 1 = word v₀ 1
  limit : word v 2 = 512
  width : word v 3 = 128
  sp : word v 4 = word v₀ 4
  score : word v 5 = cursor (word v₀ 5) 4 j
  index : word v 12 = cursor (word v₀ 12) 4096 j
  stop : word v 13 = word v₀ 13
  head : v[14] = v₀[14]
  transformer : v[15] = v₀[15]
  r8 : v[8] = v₀[8]
  r9 : v[9] = v₀[9]
  r10 : v[10] = v₀[10]
  r11 : v[11] = v₀[11]
  controls : savedControls v = savedControls v₀
  df : v[22] = v₀[22]

private theorem Row.vector {v₀ v w j} (r : Row v₀ v j) (s : VectorLoops.Stable .weighted v w) :
    Row v₀ w j := by
  obtain ⟨bx,sp,bp,r12,r13,r14,r15,ctrl⟩ := s.kept
  exact ⟨s.src.trans r.source,s.dst.trans r.out,s.limit.trans r.limit,
    (congrArg (Value.get 64) bx).trans r.width,(congrArg (Value.get 64) sp).trans r.sp,
    (congrArg (Value.get 64) bp).trans r.score,(congrArg (Value.get 64) r12).trans r.index,
    (congrArg (Value.get 64) r13).trans r.stop,r14.trans r.head,r15.trans r.transformer,
    s.r8.trans r.r8,s.r9.trans r.r9,s.r10.trans r.r10,s.r11.trans r.r11,ctrl.trans r.controls,s.df.trans r.df⟩

variable {img : Image KernelData} {π : Placement} (lookup : img.func "forward" = some (ir π))
include lookup

private theorem loadWeight {v₀ v j m} (r : Row v₀ v j) (read : Readable m (word v 5) 4) :
    ∃ w, StepsLe img 5 (atBlock 81 (b81 π) v m) (atBlock 82 (b82 π) w m) ∧ Row v₀ w j := by
  have move : ∃ w, (atBlock 81 (b81 π) v m).blockStep img = .next (atBlock 82 (b82 π) w m) ∧
      Row v₀ w j := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b81_eval]
    simp only [word] at read
    have width := r.width
    simp only [word] at width
    simp only [read,width,↓reduceIte,show (cmpSpec (BitVec.setWidth 32 (128 : BitVec 64)) 1).ZF = false by decide,
      Bool.false_eq_true,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨r.source,r.out,r.limit,r.width,r.sp,r.score,r.index,r.stop,r.head,r.transformer,
      r.r8,r.r9,r.r10,r.r11,r.controls,r.df⟩
  obtain ⟨w,go,regs⟩ := move
  exact ⟨w,StepsLe.blockAt lookup go (by decide : max 1 (counts 81).length ≤ 5),regs⟩

private theorem checkOverlap {v₀ v j m} (r : Row v₀ v j)
    (clear : ((cmpSpec (word v 1 - (word v 0 + 4)) 8).CF ||
      (cmpSpec (word v 1 - (word v 0 + 4)) 8).ZF) = false) :
    ∃ w, StepsLe img 6 (atBlock 82 (b82 π) v m) (atBlock 83 (b83 π) w m) ∧ Row v₀ w j := by
  have move : ∃ w, (atBlock 82 (b82 π) v m).blockStep img = .next (atBlock 83 (b83 π) w m) ∧
      Row v₀ w j := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b82_eval]
    simp only [word] at clear
    simp only [clear,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨r.source,r.out,r.limit,r.width,r.sp,r.score,r.index,r.stop,r.head,r.transformer,
      r.r8,r.r9,r.r10,r.r11,r.controls,r.df⟩
  obtain ⟨w,go,regs⟩ := move
  exact ⟨w,StepsLe.blockAt lookup go (by decide : max 1 (counts 82).length ≤ 6),regs⟩

private theorem checkWidth {v₀ v j m} (r : Row v₀ v j)
    (read : Readable m (word v 4 + 40) 4) (bound : memLoad m (word v 4 + 40) 32 = 127) :
    ∃ w, StepsLe img 4 (atBlock 83 (b83 π) v m) (atBlock 84 (b84 π) w m) ∧ Row v₀ w j := by
  have move : ∃ w, (atBlock 83 (b83 π) v m).blockStep img = .next (atBlock 84 (b84 π) w m) ∧
      Row v₀ w j := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b83_eval]
    simp only [word] at read bound
    simp only [read,bound,show ((cmpSpec (127 : BitVec 32) 2).CF || (cmpSpec (127 : BitVec 32) 2).ZF) = false by decide,
      Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨r.source,r.out,r.limit,r.width,r.sp,r.score,r.index,r.stop,r.head,r.transformer,
      r.r8,r.r9,r.r10,r.r11,r.controls,r.df⟩
  obtain ⟨w,go,regs⟩ := move
  exact ⟨w,StepsLe.blockAt lookup go (by decide : max 1 (counts 83).length ≤ 4),regs⟩

private theorem broadcast {v₀ v j m} (r : Row v₀ v j) :
    ∃ w, StepsLe img 10 (atBlock 84 (b84 π) v m) (atBlock 85 (b85 π) w m) ∧ Row v₀ w j ∧ word w 6 = 0 := by
  have move : ∃ w, (atBlock 84 (b84 π) v m).blockStep img = .next (atBlock 85 (b85 π) w m) ∧
      Row v₀ w j ∧ word w 6 = 0 := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b84_eval]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨⟨r.source,r.out,r.limit,r.width,r.sp,r.score,r.index,r.stop,r.head,r.transformer,
      r.r8,r.r9,r.r10,r.r11,r.controls,r.df⟩,rfl⟩
  obtain ⟨w,go,regs⟩ := move
  exact ⟨w,StepsLe.blockAt lookup go (by decide : max 1 (counts 84).length ≤ 10),regs⟩

private theorem skipTail {v₀ v j m} (r : Row v₀ v j) :
    ∃ w, StepsLe img 8 (atBlock 86 (b86 π) v m) (atBlock 91 (b91 π) w m) ∧ Row v₀ w j := by
  have move : ∃ w, (atBlock 86 (b86 π) v m).blockStep img = .next (atBlock 91 (b91 π) w m) ∧
      Row v₀ w j := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b86_eval]
    have width := r.width
    simp only [word] at width
    have mask : (cmpSpec (BitVec.setWidth 32 (128 : BitVec 64) &&& 4294967292)
        (BitVec.setWidth 32 (128 : BitVec 64))).ZF = true := by decide
    simp only [width,mask,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨r.source,r.out,r.limit,r.width,r.sp,r.score,r.index,r.stop,r.head,r.transformer,
      r.r8,r.r9,r.r10,r.r11,r.controls,r.df⟩
  obtain ⟨w,go,regs⟩ := move
  exact ⟨w,StepsLe.blockAt lookup go (by decide : max 1 (counts 86).length ≤ 8),regs⟩

private theorem nextWeight {v₀ v j m} (r : Row v₀ v j)
    (read : Readable m (word v 5) 4)
    (clear : ((cmpSpec (word v 1 - (word v 0 + 4)) 8).CF ||
      (cmpSpec (word v 1 - (word v 0 + 4)) 8).ZF) = false) :
    ∃ w, StepsLe img 8 (atBlock 92 (b92 π) v m) (atBlock 83 (b83 π) w m) ∧ Row v₀ w j := by
  have move : ∃ w, (atBlock 92 (b92 π) v m).blockStep img = .next (atBlock 83 (b83 π) w m) ∧
      Row v₀ w j := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b92_eval]
    simp only [word] at clear read
    simp only [read,clear,Bool.not_false,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨r.source,r.out,r.limit,r.width,r.sp,r.score,r.index,r.stop,r.head,r.transformer,
      r.r8,r.r9,r.r10,r.r11,r.controls,r.df⟩
  obtain ⟨w,go,regs⟩ := move
  exact ⟨w,StepsLe.blockAt lookup go (by decide : max 1 (counts 92).length ≤ 8),regs⟩


private theorem advance {v₀ v j m} (r : Row v₀ v j)
    (ri : Readable m (word v 4 + 16) 8) (rs : Readable m (word v 4 + 48) 8)
    (si : memLoad m (word v 4 + 16) 64 = 4096) (ss : memLoad m (word v 4 + 48) 64 = 16384) :
    ∃ w, StepsLe img 12 (atBlock 91 (b91 π) v m)
      (if word v 13 = word v 5 + 4 then atBlock 97 (b97 π) w m else atBlock 92 (b92 π) w m) ∧
      Row v₀ w (j+1) := by
  have move : ∃ w, (atBlock 91 (b91 π) v m).blockStep img =
      .next (if word v 13 = word v 5 + 4 then atBlock 97 (b97 π) w m else atBlock 92 (b92 π) w m) ∧
      Row v₀ w (j+1) := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b91_eval]
    simp only [word] at ri rs si ss
    simp only [word,ri,rs,↓reduceIte,cmpSpec_ZF,beq_iff_eq]
    split <;> simp only [*,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    all_goals
      refine ⟨?_,?step,?_⟩
      case step => rfl
      refine ⟨?_,r.out,r.limit,r.width,r.sp,?_,?_,r.stop,r.head,r.transformer,
        r.r8,r.r9,r.r10,r.r11,r.controls,r.df⟩
      · change word v 0 + 16384 = _
        rw [r.source,cursor_succ]; rfl
      · change word v 5 + 4 = _
        rw [r.score,cursor_succ]; rfl
      · change word v 12 + 4096 = _
        rw [r.index,cursor_succ]; rfl
  obtain ⟨w,go,regs⟩ := move
  exact ⟨w,StepsLe.blockAt lookup go (by decide : max 1 (counts 91).length ≤ 12),regs⟩

/-- Memory and registers at block 81 for one head of the frozen model. The cache
    range starts at this head in row zero and ends at its last float in row pos. -/
structure Inputs (img : Image KernelData) (v : Regs) (m : KernelData) (pos : Nat) : Prop where
  position : pos < 512
  mx : MxcsrMasked v
  limit : word v 2 = 512
  width : word v 3 = 128
  stop : word v 13 = cursor (word v 5) 4 (pos+1)
  values : Readable m (word v 0) (16384 * pos + 512)
  scores : Readable m (word v 5) (4*(pos+1))
  output : Readable m (word v 1) 512
  writable : Writable img.code m (word v 1) 512
  stack : Readable m (word v 4) 56
  injective : AllInjective m
  separateValues : NumDisjoint (word v 0,16384*pos+512) (word v 1,512)
  separateStack : NumDisjoint (word v 4,56) (word v 1,512)
  bound : memLoad m (word v 4+40) 32 = 127
  indexStride : memLoad m (word v 4+16) 64 = 4096
  byteStride : memLoad m (word v 4+48) 64 = 16384

omit lookup in
private theorem Inputs.stackLoad {v m pos k} (h : Inputs img v m pos) (frame : KeptBytes m k [(word v 1,512)])
    {off bits : Nat} (fits : Fits off (bits/8) 56) :
    memLoad k (word v 4 + BitVec.ofNat 64 off) bits = memLoad m (word v 4 + BitVec.ofNat 64 off) bits := by
  have small := fits.read h.stack
  apply frame.load_disj h.injective small.1
  intro w hw
  simp only [List.mem_singleton] at hw
  subst w
  refine ⟨h.output.1,?_⟩
  have ix := toNat_add_ofNat h.stack.1 (by have := fits.ending; have := fits.positive; omega : off < 56)
  have sep := h.separateStack
  have fin := fits.ending
  unfold NumDisjoint at sep ⊢
  dsimp only at sep ⊢
  rw [ix]
  omega

omit lookup in
private theorem Inputs.clear {v₀ v m pos j} (h : Inputs img v₀ m pos) (r : Row v₀ v j) (ij : j ≤ pos) :
    ((cmpSpec (word v 1 - (word v 0 + 4)) 8).CF || (cmpSpec (word v 1 - (word v 0 + 4)) 8).ZF) = false := by
  have fits : Fits (16384*j) 512 (16384*pos+512) := ⟨by decide,by omega⟩
  rw [r.out,r.source]
  apply VectorLoops.noOverlap (by decide : 16 ≤ 512) (fits.read h.values).1 h.output.1
  have addr := toNat_add_ofNat h.values.1 (by omega : 16384*j < 16384*pos+512)
  have sep := h.separateValues
  unfold NumDisjoint at sep ⊢
  dsimp only [cursor] at sep ⊢
  rw [addr]
  omega


/-- Accumulate the 128 floats in this head for every time from zero through pos.
    At block 97, both time cursors point one row past their last load. -/
theorem run {v : Regs} {m pos} (h : Inputs img v m pos) :
    ∃ w n, StepsLe img (11 + 618*(pos+1)) (atBlock 81 (b81 π) v m) (atBlock 97 (b97 π) w n) ∧
      Row v w (pos+1) ∧ KeptBytes m n [(word v 1,512)] := by
  have loop (remaining j : Nat) (positive : 0 < remaining) (total : j + remaining = pos+1)
      (u : Regs) (k : KernelData) (r : Row v u j) (frame : KeptBytes m k [(word v 1,512)]) :
      ∃ w n, StepsLe img (618*remaining) (atBlock 83 (b83 π) u k) (atBlock 97 (b97 π) w n) ∧
        Row v w (pos+1) ∧ KeptBytes m n [(word v 1,512)] := by
    induction remaining generalizing j u k with
    | zero => omega
    | succ tail ih =>
      have field40 : Fits 40 (32/8) 56 := ⟨by decide,by decide⟩
      obtain ⟨a,go83,ra⟩ := checkWidth lookup r (by rw [r.sp]; exact frame.readable (field40.read h.stack))
        (by rw [r.sp]; exact (h.stackLoad frame field40).trans h.bound)
      obtain ⟨b,go84,rb,zero⟩ := broadcast lookup ra
      have fits : Fits (16384*j) 512 (16384*pos+512) := ⟨by decide,by omega⟩
      obtain ⟨c,n,go85,_,stable,store⟩ := VectorLoops.run lookup .weighted b (cells := 32)
        (by decide) zero rb.limit (MxcsrMasked.of_saved rb.controls h.mx)
        (by change Readable k (word b 0) 512; rw [rb.source]; exact frame.readable (fits.read h.values))
        (by change Readable k (word b 1) 512; rw [rb.out]; exact frame.readable h.output)
        (by change Writable img.code k (word b 1) 512; rw [rb.out]; exact frame.writable h.writable)
      have rc := rb.vector stable
      change KeptBytes k n [(word b 1,512)] at store
      rw [rb.out] at store
      have updated := frame.extend store (List.mem_singleton_self _) (Nat.le_refl _) (Nat.le_refl _) h.output.1
      obtain ⟨d,go86,rd⟩ := skipTail lookup rc
      have field16 : Fits 16 (64/8) 56 := ⟨by decide,by decide⟩
      have field48 : Fits 48 (64/8) 56 := ⟨by decide,by decide⟩
      obtain ⟨e,go91,re⟩ := advance lookup rd
        (by rw [rd.sp]; exact updated.readable (field16.read h.stack))
        (by rw [rd.sp]; exact updated.readable (field48.read h.stack))
        (by rw [rd.sp]; exact (h.stackLoad updated field16).trans h.indexStride)
        (by rw [rd.sp]; exact (h.stackLoad updated field48).trans h.byteStride)
      have next : cursor (word v 5) 4 j + 4 = cursor (word v 5) 4 (j+1) := (cursor_succ ..).symm
      rw [rd.stop,h.stop,rd.score,next] at go91
      cases tail with
      | zero =>
        have last : j+1=pos+1 := by omega
        rw [last,ite_eq_left rfl] at go91
        rw [last] at re
        exact ⟨e,n,(((((go83.trans go84).trans go85).trans go86).trans go91)).mono (by decide),re,updated⟩
      | succ tail =>
        have ne : cursor (word v 5) 4 (pos+1) ≠ cursor (word v 5) 4 (j+1) := by
          intro eq
          have eq' := (BitVec.add_right_inj (word v 5)).mp eq
          have size := congrArg BitVec.toNat eq'
          simp only [BitVec.toNat_ofNat] at size
          have bound := h.position
          omega
        rw [ite_eq_right ne] at go91
        have score : Fits (4*(j+1)) 4 (4*(pos+1)) := ⟨by decide,by omega⟩
        obtain ⟨f,go92,rf⟩ := nextWeight lookup re
          (by rw [re.score]; exact updated.readable (score.read h.scores)) (h.clear re (by omega))
        obtain ⟨w,last,rest,regs,kept⟩ := ih (j+1) (by omega) (by omega) f n rf updated
        exact ⟨w,last,((((((go83.trans go84).trans go85).trans go86).trans go91).trans go92).trans rest).mono
          (by omega),regs,kept⟩
  have initial : Row v v 0 := by
    refine ⟨?_,rfl,h.limit,h.width,rfl,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ <;> simp [cursor]
  have score : Fits 0 4 (4*(pos+1)) := ⟨by decide,by omega⟩
  obtain ⟨a,s1,ra⟩ := loadWeight lookup initial (by simpa using score.read h.scores)
  obtain ⟨b,s2,rb⟩ := checkOverlap lookup ra (h.clear ra (Nat.zero_le _))
  obtain ⟨w,n,rest,regs,kept⟩ := loop (pos+1) 0 (by omega) (Nat.zero_add _) b m rb (KeptBytes.refl ..)
  exact ⟨w,n,((s1.trans s2).trans rest).mono (by omega),regs,kept⟩

end ProvableZdr.Llama2c.Compute.Forward.WeightedSum
