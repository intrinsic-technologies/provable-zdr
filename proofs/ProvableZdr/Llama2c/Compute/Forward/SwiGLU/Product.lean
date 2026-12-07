import ProvableZdr.Llama2c.Compute.Forward.Projection.Hidden.Pair
import ProvableZdr.Llama2c.Compute.Forward.SwiGLU.Phase

namespace ProvableZdr.Llama2c.Compute.Forward.SwiGLU
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open Projection Projection.Hidden
set_option maxRecDepth 18000
set_option maxHeartbeats 900000

private noncomputable abbrev π := Img.place_forward
private noncomputable abbrev πe := Img.place_expf

private theorem lookup : Img.image.func "forward" = some (ir π) :=
  Image.ofList_func (code := Img.code) Img.namesNodup (e := ⟨Img.Fn.forward.fn,π⟩)
    (i := Img.entries.findIdx (fun e => e.fn.name == "forward")) rfl

private theorem expLookups : Musl.Libm.Expf.Lookups Img.image πe := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · exact Image.ofList_func (code := Img.code) Img.namesNodup (e := ⟨Img.Fn.__math_xflowf.fn,Img.place___math_xflowf⟩)
      (i := Img.entries.findIdx (fun e => e.fn.name == "__math_xflowf")) rfl
  · exact Image.ofList_func (code := Img.code) Img.namesNodup (e := ⟨Img.Fn.__math_oflowf.fn,Img.place___math_oflowf⟩)
      (i := Img.entries.findIdx (fun e => e.fn.name == "__math_oflowf")) rfl
  · exact Image.ofList_func (code := Img.code) Img.namesNodup (e := ⟨Img.Fn.__math_uflowf.fn,Img.place___math_uflowf⟩)
      (i := Img.entries.findIdx (fun e => e.fn.name == "__math_uflowf")) rfl
  · exact Image.ofList_func (code := Img.code) Img.namesNodup (e := ⟨Img.Fn.expf.fn,πe⟩)
      (i := Img.entries.findIdx (fun e => e.fn.name == "expf")) rfl

def activationWrites (sp first : BitVec 64) : List Range :=
  [(sp+32,8),(sp+24,4),(sp+8,4),(sp-8,8),(sp-8-4,4),(first,44032)]

def projectionWrites (v : Regs) (g u : Matrix) := gateWrites v g ++ u.writes

structure ProductSpace (v : Regs) (m : KernelData) (g u : Matrix) : Prop where
  calls : CallSpace Img.image.code π πe m (word v 4)
  count : memLoad m (word v 4+248) 64 = 44032
  countKept : Outside (word v 4+248,8) (projectionWrites v g u)
  savedKept : Outside (word v 4+8,4) (projectionWrites v g u)
  one : Readable m (oneAddress π) 4
  stack : Writable Img.image.code m (word v 4) 40
  first : Readable m g.out 44032
  second : Readable m u.out 44032
  separated : ∀ r ∈ (activationWrites (word v 4) g.out).tail, Apart m (word v 4+32) 8 r.1 r.2

private theorem positive :
    let f := testFlags (((11008 : BitVec 64).setWidth 32) &&& ((11008 : BitVec 64).setWidth 32))
    (f.ZF.getD false || (f.SF.getD false != f.OF.getD false)) = false := by decide

private theorem activate {v : Regs} {m} (hidden : word v 3 = 11008) (read : Readable m (word v 4+8) 4) :
    ∃ a, StepsLe Img.image 5 (atBlock 133 (b133 π) v m) (atBlock 134 (b134 π) a m) ∧
      Keep v a ∧ word a 9 = (memLoad m (word v 4+8) 32).setWidth 64 := by
  have advance : ∃ a, (atBlock 133 (b133 π) v m).blockStep Img.image = .next (atBlock 134 (b134 π) a m) ∧
      Keep v a ∧ word a 9 = (memLoad m (word v 4+8) 32).setWidth 64 := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b133_eval]
    simp only [word] at read hidden
    simp only [read,hidden,positive,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨by scalar_keep_regs v,rfl⟩
  obtain ⟨a,step,rest⟩ := advance
  exact ⟨a,StepsLe.blockAt lookup step (by decide : max 1 (counts 133).length ≤ 5),rest⟩

/-- Execute both FFN input projections, the positive hidden-width dispatch and
    all 11,008 SiLU products. Every premise is in memory before the first call. -/
theorem productWithSpill {v m layer file q scale} (p : PairSpace v m layer file q scale)
    (s : ProductSpace v m (Site.gate.matrix v m layer file q scale) (upMatrix v m layer file q scale)) (mx : MxcsrMasked v) :
    ∃ w n, StepsLe Img.image 181434011 (atBlock 131 (b131 π) v m) (atBlock 138 (b138 π) w n) ∧
      word w 4 = word v 4 ∧ word w 5 = (Site.gate.matrix v m layer file q scale).out ∧
      word w 15 = cell (Site.gate.matrix v m layer file q scale).out 11008 ∧
      word w 13 = (memLoad m (word v 4+8) 32).setWidth 64 ∧
      (word w 9).setWidth 32 = memLoad m (word v 4+8) 32 ∧
      word w 12 = word v 12 ∧ word w 14 = word v 14 ∧ savedControls w = savedControls v ∧
      KeptBytes m n (projectionWrites v (Site.gate.matrix v m layer file q scale) (upMatrix v m layer file q scale) ++
        activationWrites (word v 4) (Site.gate.matrix v m layer file q scale).out) ∧
      SavedWord n (word v 4+112) (word v 15) ((upMatrix v m layer file q scale).writes ++ activationWrites (word v 4) (Site.gate.matrix v m layer file q scale).out) := by
  let g := Site.gate.matrix v m layer file q scale
  let u := upMatrix v m layer file q scale
  obtain ⟨a,k,project,vec,f,desc⟩ := pairWithSpill p mx
  have rd (off len : Nat) (pos : 0<len) (ending : off+len≤276) :=
    (⟨pos,ending⟩ : Fits off len 276).read p.gateSetup.stack
  have saved : Readable m (word v 4+8) 4 := rd 8 4 (by decide) (by decide)
  have count : Readable m (word v 4+248) 8 := rd 248 8 (by decide) (by decide)
  obtain ⟨b,start,keep,r9⟩ := activate vec.size (vec.sp.symm ▸ f.readable saved)
  have rsp : word b 4 = word v 4 := (congrArg (Value.get 64) keep.2.1).trans vec.sp
  have bp : word b 5 = g.out := (congrArg (Value.get 64) keep.2.2.1).trans vec.first
  have second : word b 15 = u.out := (congrArg (Value.get 64) keep.2.2.2.2.2.2.1).trans vec.second
  have ctrl := keep.2.2.2.2.2.2.2.trans vec.controls
  have savedR9 : word b 9 = (memLoad m (word v 4+8) 32).setWidth 64 := by
    rw [r9,vec.sp,f.load_disj (n := 32) p.gate.injective saved.1 s.savedKept]
  have bytes : memLoad k (word b 4+248) 64 = 44032 := by
    rw [show word b 4 = word v 4 from rsp]
    exact (f.load_disj (n := 64) p.gate.injective count.1 s.countKept).trans s.count
  have shortStack : Readable m (word v 4) 256 := p.gateSetup.stack.sub (by omega) (by omega)
  have stackSave : Writable Img.image.code m (word v 4+32) 8 := (⟨by decide,by decide⟩ : Fits 32 8 40).write s.stack
  have stackConst : Writable Img.image.code m (word v 4+24) 4 := (⟨by decide,by decide⟩ : Fits 24 4 40).write s.stack
  have separate : ∀ r ∈ (word b 4+24,4)::loopWrites b, Apart k (word b 4+32) 8 r.1 r.2 := by
    intro r hr
    simp only [loopWrites,show word b 4 = word v 4 from rsp,bp] at hr ⊢
    exact Apart.of_space' f.space (s.separated r hr)
  obtain ⟨w,n,go,endRegs,writes⟩ := phase lookup expLookups (s := rsp.symm ▸ s.calls.kept f)
    (MxcsrMasked.of_saved ctrl mx) (rsp.symm ▸ f.readable shortStack) bytes (f.readable s.one)
    (rsp.symm ▸ f.writable stackSave) (rsp.symm ▸ f.writable stackConst) (bp.symm ▸ f.readable s.first)
    (second.symm ▸ f.readable s.second) (bp.symm ▸ f.writable p.gate.dst) separate
  have footprint : [(word b 4+32,8),(word b 4+24,4)] ++ loopWrites b = activationWrites (word v 4) g.out := by
    simp only [loopWrites,show word b 4 = word v 4 from rsp,bp,activationWrites,List.cons_append,List.nil_append]
  rw [footprint] at writes
  refine ⟨w,n,((project.trans start).trans go).mono (by decide),endRegs.sp.trans rsp,endRegs.first.trans bp,
    endRegs.cursor.trans (congrArg (cell · 11008) bp),?_,?_,
    endRegs.r12.trans ((congrArg (Value.get 64) keep.2.2.2.1).trans vec.width),
    endRegs.r14.trans ((congrArg (Value.get 64) keep.2.2.2.2.2.1).trans vec.x),endRegs.controls.trans ctrl,f.trans writes,desc.after writes⟩
  · rw [endRegs.r13,savedR9]
    simp
  · rw [endRegs.size,savedR9]
    simp

theorem product {v m layer file q scale} (p : PairSpace v m layer file q scale)
    (s : ProductSpace v m (Site.gate.matrix v m layer file q scale) (upMatrix v m layer file q scale)) (mx : MxcsrMasked v) :
    ∃ w n, StepsLe Img.image 181434011 (atBlock 131 (b131 π) v m) (atBlock 138 (b138 π) w n) ∧
      word w 4 = word v 4 ∧ word w 5 = (Site.gate.matrix v m layer file q scale).out ∧
      word w 15 = cell (Site.gate.matrix v m layer file q scale).out 11008 ∧
      word w 13 = (memLoad m (word v 4+8) 32).setWidth 64 ∧
      (word w 9).setWidth 32 = memLoad m (word v 4+8) 32 ∧
      word w 12 = word v 12 ∧ word w 14 = word v 14 ∧ savedControls w = savedControls v ∧
      KeptBytes m n (projectionWrites v (Site.gate.matrix v m layer file q scale) (upMatrix v m layer file q scale) ++
        activationWrites (word v 4) (Site.gate.matrix v m layer file q scale).out) := by
  obtain ⟨w,n,step,sp,first,stop,r13,width,dim,x,ctrl,frame,_⟩ := productWithSpill p s mx
  exact ⟨w,n,step,sp,first,stop,r13,width,dim,x,ctrl,frame⟩

end ProvableZdr.Llama2c.Compute.Forward.SwiGLU
