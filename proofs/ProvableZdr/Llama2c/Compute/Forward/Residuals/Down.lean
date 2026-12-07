import ProvableZdr.Llama2c.Compute.Forward.Residuals
import ProvableZdr.Llama2c.Compute.Forward.Softmax
import ProvableZdr.Llama2c.Compute.Forward.Projection.Layer
import ProvableZdr.Llama2c.Compute.Forward.Projection.CallerStack

namespace ProvableZdr.Llama2c.Compute.Forward.Residuals.Down
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
set_option maxRecDepth 18000
set_option maxHeartbeats 900000

/-- Register values reloaded before the layer-counter block. R11 carries the
    previously saved R9D and XMM3 contains the RMSnorm divisor. -/
structure Reloaded (m : KernelData) (v w : Regs) : Prop where
  output : word w 3 = word v 3
  sp : word w 4 = word v 4
  bp : word w 5 = memLoad m (word v 4+16) 64
  r8 : word w 8 = memLoad m (word v 4+184) 64
  r9 : word w 9 = 4095
  r10 : w[10] = v[10]
  r11 : word w 11 = (memLoad m (word v 4+8) 32).setWidth 64
  r12 : w[12] = v[12]
  r13 : word w 13 = memLoad m (word v 4+256) 64
  x : word w 14 = word v 14
  r15 : w[15] = v[15]
  divisor : Value.get 128 w[26] = movsLoadSpec 32 (memLoad m (word v 4+196) 32)
  controls : savedControls w = savedControls v

private theorem Reloaded.trans {m u v w} (r : Reloaded m u v) (l : Live v w) : Reloaded m u w := by
  obtain ⟨bx,sp,bp,r12,r13,r14,r15,ctrl⟩ := l.kept
  exact ⟨(congrArg (Value.get 64) bx).trans r.output,(congrArg (Value.get 64) sp).trans r.sp,
    (congrArg (Value.get 64) bp).trans r.bp,(congrArg (Value.get 64) l.r8).trans r.r8,
    (congrArg (Value.get 64) l.r9).trans r.r9,l.r10.trans r.r10,(congrArg (Value.get 64) l.r11).trans r.r11,
    r12.trans r.r12,(congrArg (Value.get 64) r13).trans r.r13,(congrArg (Value.get 64) r14).trans r.x,
    r15.trans r.r15,(congrArg (Value.get 128) l.divisor).trans r.divisor,ctrl.trans r.controls⟩

variable {img : Image KernelData} {π : Placement} (lookup : img.func "forward" = some (ir π))
include lookup

private theorem restore {v : Regs} {m} (read : Readable m (word v 4+8) 4) (dim : word v 12 = 4096) :
    ∃ w, StepsLe img 8 (atBlock 140 (b140 π) v m) (atBlock 141 (b141 π) w m) ∧ Keep v w ∧
      word w 9 = (memLoad m (word v 4+8) 32).setWidth 64 ∧ w[10] = v[10] := by
  have go : ∃ w, (atBlock 140 (b140 π) v m).blockStep img = .next (atBlock 141 (b141 π) w m) ∧ Keep v w ∧
      word w 9 = (memLoad m (word v 4+8) 32).setWidth 64 ∧ w[10] = v[10] := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b140_eval]
    have test : Softmax.matmulStatusBad v = false := by unfold Softmax.matmulStatusBad; simp only [word] at dim; rw [dim]; decide
    simp only [word] at read
    simp only [Softmax.matmulStatusBad] at test
    simp only [read,test,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨by scalar_keep_regs v,rfl,rfl⟩
  obtain ⟨w,step,h⟩ := go
  exact ⟨w,StepsLe.blockAt lookup step (by decide : max 1 (counts 140).length ≤ 8),h⟩

private theorem reload {a v : Regs} {m} (k : Keep v a) (r9 : word a 9 = (memLoad m (word v 4+8) 32).setWidth 64)
    (r10 : a[10] = v[10]) (stack : Readable m (word v 4) 264)
    (width : memLoad m (word v 4+92) 32 = 4096) (bound : memLoad m (word v 4+192) 32 = 4095) :
    ∃ w, StepsLe img 18 (atBlock 141 (b141 π) a m) (atBlock 142 (b142 π) w m) ∧
      word w 7 = 4096 ∧ Reloaded m v w := by
  have sp : word a 4 = word v 4 := congrArg (Value.get 64) k.2.1
  have go : ∃ w, (atBlock 141 (b141 π) a m).blockStep img = .next (atBlock 142 (b142 π) w m) ∧
      word w 7 = 4096 ∧ Reloaded m v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b141_eval]
    simp only [word] at sp width bound
    have access (off len : Nat) (pos : 0<len) (endAt : off+len≤264) :
        Readable m (Value.get 64 v[4]+BitVec.ofNat 64 off) len := (Fits.read ⟨pos,endAt⟩ stack)
    rw [sp]
    have a92 : Readable m (Value.get 64 v[4]+92) 4 := access 92 4 (by decide) (by decide)
    have a16 : Readable m (Value.get 64 v[4]+16) 8 := access 16 8 (by decide) (by decide)
    have a184 : Readable m (Value.get 64 v[4]+184) 8 := access 184 8 (by decide) (by decide)
    have a256 : Readable m (Value.get 64 v[4]+256) 8 := access 256 8 (by decide) (by decide)
    have a192 : Readable m (Value.get 64 v[4]+192) 4 := access 192 4 (by decide) (by decide)
    have a196 : Readable m (Value.get 64 v[4]+196) 4 := access 196 4 (by decide) (by decide)
    simp only [a92,a16,a184,a256,a192,a196,width,bound,show (cmpSpec (4096 : BitVec 32) 1).ZF = false by decide,
      Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?step,?_,?_⟩
    case step => rfl
    · rfl
    · obtain ⟨bx,_,_,r12,_,r14,r15,ctrl⟩ := k
      refine ⟨congrArg (Value.get 64) bx,sp,rfl,rfl,rfl,r10,?_,r12,rfl,congrArg (Value.get 64) r14,r15,rfl,ctrl⟩
      change ((word a 9).setWidth 32).setWidth 64 = _
      rw [r9]; simp
  obtain ⟨w,step,h⟩ := go
  exact ⟨w,StepsLe.blockAt lookup step (by decide : max 1 (counts 141).length ≤ 18),h⟩

private theorem overlap {v : Regs} {m} (clear : Softmax.matmulRowDone v = false) :
    ∃ w, StepsLe img 8 (atBlock 142 (b142 π) v m) (atBlock 143 (b143 π) w m) ∧ Live v w ∧ word w 7 = word v 7 := by
  have go : ∃ w, (atBlock 142 (b142 π) v m).blockStep img = .next (atBlock 143 (b143 π) w m) ∧
      Live v w ∧ word w 7 = word v 7 := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b142_eval]
    simp only [Softmax.matmulRowDone] at clear
    simp only [clear,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨⟨by scalar_keep_regs v,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  obtain ⟨w,step,h⟩ := go
  exact ⟨w,StepsLe.blockAt lookup step (by decide : max 1 (counts 142).length ≤ 8),h⟩

private theorem count {v : Regs} {m} (bound : word v 9 = 4095) :
    ∃ w, StepsLe img 4 (atBlock 143 (b143 π) v m) (atBlock 144 (b144 π) w m) ∧ Live v w ∧ word w 7 = word v 7 := by
  have go : ∃ w, (atBlock 143 (b143 π) v m).blockStep img = .next (atBlock 144 (b144 π) w m) ∧
      Live v w ∧ word w 7 = word v 7 := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b143_eval]
    simp only [word] at bound
    have clear : ((cmpSpec ((4095 : BitVec 64).setWidth 32) 2).CF || (cmpSpec ((4095 : BitVec 64).setWidth 32) 2).ZF) = false := by decide
    simp only [bound,clear,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨⟨by scalar_keep_regs v,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  obtain ⟨w,step,h⟩ := go
  exact ⟨w,StepsLe.blockAt lookup step (by decide : max 1 (counts 143).length ≤ 4),h⟩

theorem run {v : Regs} {m} (dim : word v 12=4096) (mx : MxcsrMasked v) (stack : Readable m (word v 4) 264)
    (width : memLoad m (word v 4+92) 32 = 4096) (bound : memLoad m (word v 4+192) 32 = 4095)
    (src : Readable m (word v 3) 16384) (dst : Readable m (word v 14) 16384)
    (wr : Writable img.code m (word v 14) 16384) (apart : NumDisjoint (word v 3,16384) (word v 14,16384))
    (stackApart : Apart m (word v 4+92) 4 (word v 14) 16384) :
    ∃ w n, StepsLe img 18488 (atBlock 140 (b140 π) v m) (atBlock 151 (b151 π) w n) ∧
      Reloaded m v w ∧ KeptBytes m n [(word v 14,16384)] := by
  obtain ⟨a,s1,ka,r9,r10⟩ := restore lookup ((⟨by decide,by decide⟩ : Fits 8 4 264).read stack) dim
  obtain ⟨b,s2,size,rb⟩ := reload lookup ka r9 r10 stack width bound
  have clear : Softmax.matmulRowDone b = false := by
    change ((cmpSpec (word b 14-(word b 3+4)) 8).CF || (cmpSpec (word b 14-(word b 3+4)) 8).ZF) = false
    rw [rb.output,rb.x]; exact VectorLoops.noOverlap (by decide : 16 ≤ 16384) src.1 dst.1 apart
  obtain ⟨c,s3,bc,csize⟩ := overlap lookup clear
  have rc := rb.trans bc
  obtain ⟨d,s4,cd,dsize⟩ := count lookup rc.r9
  have rd := rc.trans cd
  obtain ⟨w,n,add,endRegs,frame⟩ := ffn lookup (MxcsrMasked.of_saved rd.controls mx) (dsize.trans (csize.trans size))
    (rd.output.symm ▸ src) (rd.x.symm ▸ dst) (rd.x.symm ▸ wr)
    (by rw [rd.sp]; exact (⟨by decide,by decide⟩ : Fits 92 4 264).read stack)
    (rd.sp.symm ▸ width) (by rw [rd.sp,rd.x]; exact stackApart)
  exact ⟨w,n,(((((s1.trans s2).trans s3).trans s4).trans add)).mono (by decide),rd.trans endRegs,rd.x ▸ frame⟩


omit lookup in
/-- The down projection returns to block 140, followed by the full FFN residual.
    The reloaded pointers and divisor at block 151 refer to the original caller
    stack. The register witness relates the projection's saved registers to
    the reloads used by the layer counter. -/
theorem project {v m layer file q scale} (h : Projection.Layer.Setup .down v m)
    (p : Projection.MemoryPre Img.image.code Img.place_matmul m
      (Projection.Layer.Site.matrix .down v m layer file q scale))
    (dim : word v 12=4096) (mx : MxcsrMasked v) (stack : Readable m (word v 4) 264)
    (width : memLoad m (word v 4+92) 32 = 4096) (bound : memLoad m (word v 4+192) 32 = 4095)
    (source : Readable m (Projection.Layer.Site.matrix .down v m layer file q scale).out 16384)
    (dst : Readable m (word v 14) 16384) (wr : Writable Img.image.code m (word v 14) 16384)
    (apart : NumDisjoint ((Projection.Layer.Site.matrix .down v m layer file q scale).out,16384) (word v 14,16384))
    (callerApart : NumDisjoint (word v 4,264) ((Projection.Layer.Site.matrix .down v m layer file q scale).out,16384))
    (savedApart : Apart m (word v 4+92) 4 (word v 14) 16384) :
    ∃ a w n, StepsLe Img.image 90257520 (atBlock 139 (b139 Img.place_forward) v m)
        (atBlock 151 (b151 Img.place_forward) w n) ∧ word a 4 = word v 4 ∧
      Projection.Layer.Live v a (Projection.Layer.Site.matrix .down v m layer file q scale).out ∧
      Reloaded m a w ∧ KeptBytes m n ((Projection.Layer.Site.matrix .down v m layer file q scale).writes ++ [(word v 14,16384)]) := by
  let l := Projection.Layer.Site.matrix .down v m layer file q scale
  obtain ⟨a,k,call,sp,live,frame⟩ := Projection.Layer.run .down h p mx
  have load (off bits : Nat) (fit : Fits off (bits/8) 264) :
      memLoad k (word a 4+BitVec.ofNat 64 off) bits = memLoad m (word a 4+BitVec.ofNat 64 off) bits := by
    rw [sp]; exact p.callerLoad frame stack fit callerApart
  have lookupForward : Img.image.func "forward" = some (ir Img.place_forward) :=
    Image.ofList_func (code := Img.code) Img.namesNodup (e := ⟨Img.Fn.forward.fn,Img.place_forward⟩)
      (i := Img.entries.findIdx (fun e => e.fn.name == "forward")) rfl
  obtain ⟨w,n,add,reloaded,store⟩ := run lookupForward (live.r12.trans dim) (MxcsrMasked.of_saved live.controls mx)
    (sp.symm ▸ frame.readable stack)
    ((load 92 32 ⟨by decide,by decide⟩).trans (sp.symm ▸ width))
    ((load 192 32 ⟨by decide,by decide⟩).trans (sp.symm ▸ bound))
    (by rw [live.output]; exact frame.readable source) (by rw [live.r14]; exact frame.readable dst)
    (by rw [live.r14]; exact frame.writable wr) (by rw [live.output,live.r14]; exact apart)
    (by rw [sp,live.r14]; exact Apart.of_space' frame.space savedApart)
  rw [live.r14] at store
  refine ⟨a,w,n,(call.trans add).mono (by decide),sp,live,?_,frame.trans store⟩
  exact { reloaded with
    bp := reloaded.bp.trans (load 16 64 ⟨by decide,by decide⟩)
    r8 := reloaded.r8.trans (load 184 64 ⟨by decide,by decide⟩)
    r11 := reloaded.r11.trans (congrArg (BitVec.setWidth 64) (load 8 32 ⟨by decide,by decide⟩))
    r13 := reloaded.r13.trans (load 256 64 ⟨by decide,by decide⟩)
    divisor := reloaded.divisor.trans (congrArg (movsLoadSpec 32) (load 196 32 ⟨by decide,by decide⟩)) }

end ProvableZdr.Llama2c.Compute.Forward.Residuals.Down
