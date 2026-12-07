import ProvableZdr.Llama2c.Compute.Forward.QKV.Triple
import ProvableZdr.Llama2c.Compute.Forward.Rope.Rotation.Initialize
import ProvableZdr.Llama2c.Basic.Direction.Frozen

namespace ProvableZdr.Llama2c.Compute.Forward.QKV
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open Projection (Outside)
open Rope
private noncomputable abbrev img := Img.image
private noncomputable abbrev π := Img.place_forward

def buffers (v : Regs) (m : KernelData) : Rotation.Buffers := ⟨word v 4,memLoad m (model v m+208) 64,memLoad m (model v m+216) 64⟩

structure RotationInput (v : Regs) (m : KernelData) (pos : Nat) (W : List Range) : Prop where
  entry : Rotation.Entry m (buffers v m) pos
  posLt : pos<512
  keepPosition : Outside (word v 4+76,4) W
  keepWidth : Outside (word v 4+136,4) W
  keepROM : Outside (0x413000,8192) W
  descriptor : Outside (word v 4+112,8) (Rotation.exactWrites (buffers v m))
  offset : Outside (word v 4+208,8) (Rotation.exactWrites (buffers v m))

theorem RotationInput.after {v m n pos W} (p : RotationInput v m pos W) (f : KeptBytes m n W) :
    Rotation.Entry n (buffers v m) pos := by
  let b := buffers v m
  have e := p.entry
  have st := e.stack
  have stack : Rotation.Stack n b.sp := ⟨st.low,f.readable st.below,f.writable st.scratch,f.readable st.body,f.writable st.outputs⟩
  refine ⟨e.injective.of_space f.space,?_,stack,f.writable e.locals,?_,?_,f.readable e.qRead,f.writable e.qWrite,
    f.readable e.kRead,f.writable e.kWrite,e.romApart,e.inputsApart⟩
  · intro a len lo hi
    obtain ⟨rd,value⟩ := e.coefficients a len lo hi
    refine ⟨f.readable rd,Eq.trans ?_ value⟩
    apply f.load_disj e.injective (by simpa using rd.1)
    intro y hy
    obtain ⟨user,apart⟩ := p.keepROM y hy
    refine ⟨user,?_⟩
    change 0x413000+8192≤y.1.toNat ∨ y.1.toNat+y.2≤0x413000 at apart
    change a.toNat+8*len/8≤y.1.toNat ∨ y.1.toNat+y.2≤a.toNat
    omega
  · exact (f.load_disj (a:=word v 4+76) (n:=32) e.injective ((⟨by decide,by decide⟩ : Fits 76 4 304).read st.body).1 p.keepPosition).trans e.position
  · exact (f.load_disj (a:=word v 4+136) (n:=32) e.injective ((⟨by decide,by decide⟩ : Fits 136 4 304).read st.body).1 p.keepWidth).trans e.kv

private theorem start {a k} (rd : Readable k (word a 4+8) 4) (width : memLoad k (word a 4+8) 32=128) (dim : word a 12=4096) :
    ∃ b, StepsLe img 3 (atBlock 31 (b31 π) a k) (atBlock 32 (b32 π) b k) ∧
      b[3]=a[3] ∧ b[4]=a[4] ∧ b[5]=a[5] ∧ b[12]=a[12] ∧ b[14]=a[14] ∧ (word b 9).setWidth 32=128 ∧ savedControls b=savedControls a := by
  have positive : (let f:=testFlags (((4096 : BitVec 64).setWidth 32) &&& ((4096 : BitVec 64).setWidth 32));
    f.ZF.getD false || (f.SF.getD false != f.OF.getD false))=false := by decide
  have go : ∃ b, (atBlock 31 (b31 π) a k).blockStep img=.next (atBlock 32 (b32 π) b k) ∧
      b[3]=a[3] ∧ b[4]=a[4] ∧ b[5]=a[5] ∧ b[12]=a[12] ∧ b[14]=a[14] ∧ (word b 9).setWidth 32=128 ∧ savedControls b=savedControls a := by
    simp only [word] at rd width dim
    unfold atBlock; rw [Thread.blockStep_enter lookup,b31_eval]
    simp only [rd,width,dim,positive,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?go,?_⟩
    case go => rfl
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨b,step,live⟩ := go
  exact ⟨b,StepsLe.blockAt lookup step (by decide),live⟩

/-- Execute the Q/K/V projections and all 2,048 query/key rotations of this
    layer. The proof checks the short sincosf path at every linked call. -/
theorem rotary {v m layer pos file q scale} (p : QueryInput v m layer file q scale)
    (key : Operand .key v m layer file q scale (queryWrites v m layer file q scale))
    (value : Operand .value v m layer file q scale (throughKey v m layer file q scale))
    (keepPtr : Outside (word v 4+112,8) ((matrix .key v m layer file q scale).writes ++ (matrix .value v m layer file q scale).writes))
    (keepOffset : Outside (word v 4+208,8) ((matrix .key v m layer file q scale).writes ++ (matrix .value v m layer file q scale).writes))
    (width : memLoad m (word v 4+8) 32=128) (keepWidth : Outside (word v 4+8,4) (writes v m layer file q scale))
    (space : RotationInput v m pos (writes v m layer file q scale)) (ctrl : Rope.Powf.DefaultControl v) :
    ∃ w n, StepsLe img (100847799+(counts 32).length+602112) (atBlock 28 (b28 π) v m) (atBlock 40 (b40 π) w n) ∧
      Rotation.Registers (buffers v m) 2048 w ∧ savedControls w=savedControls v ∧ w[22]=v[22] ∧
      memLoad n (word v 4+64) 64=word v 14 ∧ memLoad n (word v 4+112) 64=word v 5 ∧
      memLoad n (word v 4+208) 64=delta layer ∧ KeptBytes m n (writes v m layer file q scale ++ Rotation.exactWrites (buffers v m)) := by
  obtain ⟨a,k,three,r,f⟩ := triple p key value keepPtr keepOffset width keepWidth (Rope.maskedControl ctrl)
  obtain ⟨b,branch,bx,sp,bp,dim,x,head,bc⟩ := start (r.sp.symm ▸ f.readable (p.stack.readAt 8 4 (by decide) (by decide)))
    (r.sp.symm ▸ r.savedWidth) r.dim
  have control := bc.trans r.controls
  obtain ⟨w,n,rot,rs,fc,_,wr,saved⟩ := Rotation.phaseKept k (buffers v m) pos (space.after f) space.posLt b
    ((congrArg (Value.get 64) sp).trans r.sp) ((congrArg (Value.get 64) bx).trans r.query) ((congrArg (Value.get 64) bp).trans r.key)
    ((congrArg (Value.get 64) dim).trans r.dim) head ((congrArg Prod.snd control).trans ctrl)
  have total := (three.trans branch).trans rot
  have paid := total.mono (by omega : 100847796+3+((counts 32).length+602112)≤100847799+(counts 32).length+602112)
  exact ⟨w,n,paid,rs,fc.trans control,Basic.Direction.steps Basic.Direction.frozen lookup (b:=28) (body:=b28 π) rfl paid,
    saved.trans ((congrArg (Value.get 64) x).trans r.residual),
    (wr.load_disj (a:=word v 4+112) (n:=64) (p.kernel.injective.of_space f.space)
      (p.stack.readAt 112 8 (by decide) (by decide)).1 space.descriptor).trans r.savedPtr,
    (wr.load_disj (a:=word v 4+208) (n:=64) (p.kernel.injective.of_space f.space)
      (p.stack.readAt 208 8 (by decide) (by decide)).1 space.offset).trans r.savedOffset,f.trans wr⟩

end ProvableZdr.Llama2c.Compute.Forward.QKV
