import ProvableZdr.Llama2c.Compute.Forward.Projection.CallerStack
import ProvableZdr.Llama2c.Compute.Forward.Residuals
import ProvableZdr.Llama2c.Compute.Forward.Softmax
import ProvableZdr.Llama2c.Compute.Forward.Projection.Layer

namespace ProvableZdr.Llama2c.Compute.Forward.Residuals.Attention
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

/-- Block 101 reloads R9D from the stack word preserved across the projection. -/
structure Restored (v w : Regs) (m : KernelData) : Prop where
  kept : Keep v w
  r8 : w[8] = v[8]
  r9 : word w 9 = (memLoad m (word v 4+8) 32).setWidth 64
  r10 : w[10] = v[10]
  r11 : w[11] = v[11]
  divisor : w[26] = v[26]

theorem Restored.trans {u v w m} (a : Restored u v m) (b : Live v w) : Restored u w m :=
  ⟨a.kept.trans b.kept,b.r8.trans a.r8,(congrArg (Value.get 64) b.r9).trans a.r9,b.r10.trans a.r10,
    b.r11.trans a.r11,b.divisor.trans a.divisor⟩

variable {img : Image KernelData} {π : Placement} (lookup : img.func "forward" = some (ir π))
include lookup

private theorem restore {v : Regs} {m} (read : Readable m (word v 4+8) 4) (dim : word v 12 = 4096) :
    ∃ w, StepsLe img 30 (atBlock 101 (b101 π) v m) (atBlock 102 (b102 π) w m) ∧ Restored v w m := by
  have go : ∃ w, (atBlock 101 (b101 π) v m).blockStep img = .next (atBlock 102 (b102 π) w m) ∧ Restored v w m := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b101_eval]
    have test : Softmax.matmulStatusBad v = false := by unfold Softmax.matmulStatusBad; simp only [word] at dim; rw [dim]; decide
    simp only [Softmax.matmulStatusBad] at test
    simp only [word] at read
    simp only [read,test,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨by scalar_keep_regs v,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨w,step,h⟩ := go
  exact ⟨w,StepsLe.blockAt lookup step (by decide : max 1 (counts 101).length ≤ 30),h⟩

private theorem width {v : Regs} {m} (dim : word v 12 = 4096) :
    ∃ w, StepsLe img 10 (atBlock 102 (b102 π) v m) (atBlock 103 (b103 π) w m) ∧ Live v w := by
  have go : ∃ w, (atBlock 102 (b102 π) v m).blockStep img = .next (atBlock 103 (b103 π) w m) ∧ Live v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b102_eval]
    have test : Softmax.matmulStatusOne v ≠ true := by unfold Softmax.matmulStatusOne; simp only [word] at dim; rw [dim]; decide
    simp only [Softmax.matmulStatusOne] at test
    simp only [test,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨by scalar_keep_regs v,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨w,step,h⟩ := go
  exact ⟨w,StepsLe.blockAt lookup step (by decide : max 1 (counts 102).length ≤ 10),h⟩

private theorem overlap {v : Regs} {m} (test : Softmax.matmulRowDone v = false) :
    ∃ w, StepsLe img 12 (atBlock 103 (b103 π) v m) (atBlock 104 (b104 π) w m) ∧ Live v w := by
  have go : ∃ w, (atBlock 103 (b103 π) v m).blockStep img = .next (atBlock 104 (b104 π) w m) ∧ Live v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b103_eval]
    simp only [Softmax.matmulRowDone] at test
    simp only [test,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨by scalar_keep_regs v,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨w,step,h⟩ := go
  exact ⟨w,StepsLe.blockAt lookup step (by decide : max 1 (counts 103).length ≤ 12),h⟩

private theorem vectorSize {v : Regs} {m} (dim : word v 12 = 4096)
    (read : Readable m (word v 4+192) 4) (bound : memLoad m (word v 4+192) 32 = 4095) :
    ∃ w, StepsLe img 14 (atBlock 104 (b104 π) v m) (atBlock 105 (b105 π) w m) ∧ word w 2 = 4096 ∧ Live v w := by
  have go : ∃ w, (atBlock 104 (b104 π) v m).blockStep img = .next (atBlock 105 (b105 π) w m) ∧ word w 2 = 4096 ∧ Live v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b104_eval]
    simp only [word] at read bound dim
    have test : ((cmpSpec (4095 : BitVec 32) 2).CF || (cmpSpec (4095 : BitVec 32) 2).ZF) = false := by decide
    simp only [read,bound,test,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?step,?_,?_⟩
    case step => rfl
    · change ((Value.get 64 v[12]).setWidth 32).setWidth 64 = 4096; rw [dim]; decide
    · exact ⟨by scalar_keep_regs v,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨w,step,h⟩ := go
  exact ⟨w,StepsLe.blockAt lookup step (by decide : max 1 (counts 104).length ≤ 14),h⟩

/-- From the projection return, check the release dimensions and buffer separation,
    add the full residual and select the FFN normalization reload. -/
theorem run {v : Regs} {m} (dim : word v 12=4096) (mx : MxcsrMasked v)
    (saved : Readable m (word v 4+8) 4) (count : Readable m (word v 4+192) 4)
    (bound : memLoad m (word v 4+192) 32 = 4095)
    (src : Readable m (word v 3) 16384) (dst : Readable m (word v 14) 16384)
    (wr : Writable img.code m (word v 14) 16384) (apart : NumDisjoint (word v 3,16384) (word v 14,16384)) :
    ∃ w n, StepsLe img 18516 (atBlock 101 (b101 π) v m) (atBlock 179 (b179 π) w n) ∧
      Restored v w m ∧ KeptBytes m n [(word v 14,16384)] := by
  obtain ⟨a,s1,ra⟩ := restore lookup saved dim
  obtain ⟨b,s2,ab⟩ := width lookup ((congrArg (Value.get 64) ra.kept.2.2.2.1).trans dim)
  have rb := ra.trans ab
  have bx : word b 3 = word v 3 := congrArg (Value.get 64) rb.kept.1
  have x : word b 14 = word v 14 := congrArg (Value.get 64) rb.kept.2.2.2.2.2.1
  have clear : Softmax.matmulRowDone b = false := by
    change ((cmpSpec (word b 14-(word b 3+4)) 8).CF || (cmpSpec (word b 14-(word b 3+4)) 8).ZF) = false
    rw [bx,x]
    exact VectorLoops.noOverlap (by decide : 16 ≤ 16384) src.1 dst.1 apart
  obtain ⟨c,s3,bc⟩ := overlap lookup clear
  have rc := rb.trans bc
  have sp : word c 4 = word v 4 := congrArg (Value.get 64) rc.kept.2.1
  obtain ⟨d,s4,size,cd⟩ := vectorSize lookup ((congrArg (Value.get 64) rc.kept.2.2.2.1).trans dim)
    (sp.symm ▸ count) (sp.symm ▸ bound)
  have rd := rc.trans cd
  have source : word d 3 = word v 3 := congrArg (Value.get 64) rd.kept.1
  have out : word d 14 = word v 14 := congrArg (Value.get 64) rd.kept.2.2.2.2.2.1
  obtain ⟨w,n,add,last,frame⟩ := attention lookup (MxcsrMasked.of_saved rd.kept.2.2.2.2.2.2.2 mx) size
    ((congrArg (Value.get 64) rd.kept.2.2.2.1).trans dim) (source.symm ▸ src) (out.symm ▸ dst) (out.symm ▸ wr)
  exact ⟨w,n,(((((s1.trans s2).trans s3).trans s4).trans add)).mono (by decide),rd.trans last,out ▸ frame⟩

omit lookup in
/-- Run the frozen attention output matmul and add its entire output into x.
    At block 179 RBX holds the projected vector, R14 holds x, and R9D is the
    caller's saved word. -/
theorem project {v m layer file q scale} (h : Projection.Layer.Setup .attention v m)
    (p : Projection.MemoryPre Img.image.code Img.place_matmul m
      (Projection.Layer.Site.matrix .attention v m layer file q scale))
    (dim : word v 12=4096) (mx : MxcsrMasked v) (stack : Readable m (word v 4) 196)
    (bound : memLoad m (word v 4+192) 32 = 4095)
    (source : Readable m (Projection.Layer.Site.matrix .attention v m layer file q scale).out 16384)
    (dst : Readable m (word v 14) 16384) (wr : Writable Img.image.code m (word v 14) 16384)
    (apart : NumDisjoint ((Projection.Layer.Site.matrix .attention v m layer file q scale).out,16384) (word v 14,16384))
    (stackApart : NumDisjoint (word v 4,196) ((Projection.Layer.Site.matrix .attention v m layer file q scale).out,16384)) :
    ∃ w n, StepsLe Img.image 33634444 (atBlock 100 (b100 Img.place_forward) v m)
        (atBlock 179 (b179 Img.place_forward) w n) ∧
      word w 4 = word v 4 ∧ word w 3 = (Projection.Layer.Site.matrix .attention v m layer file q scale).out ∧
      word w 14 = word v 14 ∧ word w 9 = (memLoad m (word v 4+8) 32).setWidth 64 ∧
      word w 12 = word v 12 ∧ word w 13 = word v 13 ∧ word w 15 = word v 15 ∧
      word w 5 = word v 5 ∧ savedControls w = savedControls v ∧
      KeptBytes m n ((Projection.Layer.Site.matrix .attention v m layer file q scale).writes ++ [(word v 14,16384)]) := by
  obtain ⟨a,k,call,sp,live,frame⟩ := Projection.Layer.run .attention h p mx
  have lookupForward : Img.image.func "forward" = some (ir Img.place_forward) :=
    Image.ofList_func (code := Img.code) Img.namesNodup (e := ⟨Img.Fn.forward.fn,Img.place_forward⟩)
      (i := Img.entries.findIdx (fun e => e.fn.name == "forward")) rfl
  have read (off : Nat) (fit : off+4 ≤ 196) :
      Readable k (word a 4+BitVec.ofNat 64 off) 4 := by
    rw [sp]; exact frame.readable ((⟨by decide,fit⟩ : Fits off 4 196).read stack)
  have width : memLoad k (word a 4+192) 32 = 4095 := by
    rw [sp]; exact (p.callerLoad frame stack (off := 192) (bits := 32) ⟨by decide,by decide⟩ stackApart).trans bound
  have count : memLoad k (word a 4+8) 32 = memLoad m (word v 4+8) 32 := by
    rw [sp]; exact p.callerLoad frame stack (off := 8) (bits := 32) ⟨by decide,by decide⟩ stackApart
  obtain ⟨w,n,add,rest,writes⟩ := run lookupForward (live.r12.trans dim)
    (MxcsrMasked.of_saved live.controls mx) (read 8 (by decide)) (read 192 (by decide)) width
    (by rw [live.output]; exact frame.readable source)
    (by rw [live.r14]; exact frame.readable dst)
    (by rw [live.r14]; exact frame.writable wr)
    (by rw [live.output,live.r14]; exact apart)
  obtain ⟨bx,rsp,bp,r12,r13,r14,r15,ctrl⟩ := rest.kept
  rw [live.r14] at writes
  exact ⟨w,n,(call.trans add).mono (by decide),(congrArg (Value.get 64) rsp).trans sp,
    (congrArg (Value.get 64) bx).trans live.output,(congrArg (Value.get 64) r14).trans live.r14,
    rest.r9.trans (congrArg (BitVec.setWidth 64) count),(congrArg (Value.get 64) r12).trans live.r12,
    (congrArg (Value.get 64) r13).trans live.r13,(congrArg (Value.get 64) r15).trans live.r15,
    (congrArg (Value.get 64) bp).trans live.bp,ctrl.trans live.controls,frame.trans writes⟩

end ProvableZdr.Llama2c.Compute.Forward.Residuals.Attention
