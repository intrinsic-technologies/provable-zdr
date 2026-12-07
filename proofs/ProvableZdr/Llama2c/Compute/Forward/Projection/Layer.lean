import ProvableZdr.Llama2c.Compute.Forward.Projection.Invoke
import ProvableZdr.Llama2c.Img.Evals71
import ProvableZdr.Llama2c.Img.Evals79

namespace ProvableZdr.Llama2c.Compute.Forward.Projection.Layer
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
set_option maxRecDepth 18000
set_option maxHeartbeats 1000000

inductive Site where
  | attention | down

private noncomputable abbrev π := Img.place_forward
private theorem lookup : Img.image.func "forward" = some (ir π) :=
  Image.ofList_func (code := Img.code) Img.namesNodup (e := ⟨Img.Fn.forward.fn,π⟩)
    (i := Img.entries.findIdx (fun e => e.fn.name == "forward")) rfl

def Site.label : Site → Nat | .attention => 100 | .down => 139

noncomputable def Site.body : Site → Body KernelData | .attention => b100 π | .down => b139 π
noncomputable def Site.target : Site → Body KernelData | .attention => b101 π | .down => b140 π
noncomputable def Site.pc : Site → BitVec 64 | .attention => π.pc code 693 | .down => π.pc code 925

def Site.kind : Site → Weight | .attention => .attentionOut | .down => .down
def Site.transformer (s : Site) (v : Regs) (m : KernelData) := match s with
  | .attention => word v 3 | .down => memLoad m (word v 4+56) 64

def Site.outputField : Site → BitVec 64 | .attention => 152 | .down => 144
def Site.descriptorField : Site → BitVec 64 | .attention => 88 | .down => 104

def Site.matrix (s : Site) (v : Regs) (m : KernelData) (layer : Nat) (file q scale : BitVec 64) : Matrix :=
  ⟨s.kind,layer,file,q,scale,word v 15,
    memLoad m (word v 4+208) 64 + memLoad m (s.transformer v m+s.descriptorField) 64,
    memLoad m (s.transformer v m+s.outputField) 64,word v 4⟩

structure Setup (s : Site) (v : Regs) (m : KernelData) : Prop where
  layerOffset : Readable m (word v 4+208) 8
  output : Readable m (s.transformer v m+s.outputField) 8
  descriptor : Readable m (s.transformer v m+s.descriptorField) 8
  width : (word v 12).setWidth 32 = 4096
  ffn : s = .down → Readable m (word v 4+56) 8 ∧ (word v 13).setWidth 32 = 11008

structure Live (v w : Regs) (out : BitVec 64) : Prop where
  output : word w 3 = out
  bp : word w 5 = word v 5
  r12 : word w 12 = word v 12
  r13 : word w 13 = word v 13
  r14 : word w 14 = word v 14
  r15 : word w 15 = word v 15
  controls : savedControls w = savedControls v

private theorem enter (s : Site) {v m layer file q scale} (h : Setup s v m)
    (space : MemoryPre Img.image.code Img.place_matmul m (s.matrix v m layer file q scale)) :
    ∃ a, (atBlock s.label s.body v m).blockStep Img.image = .ofOption
      (Thread.enterFn Img.image "matmul" a (memStore m (word v 4-8) s.pc)
        [.call "forward" (s.label+1) (some ⟨64,s.pc⟩)]) ∧
      Arguments (s.matrix v m layer file q scale) a ∧ Live v a (s.matrix v m layer file q scale).out := by
  have push : Writable Img.image.code m (word v 4-8) 8 := space.push
  obtain ⟨delta,out,desc,dim,ffn⟩ := h
  cases s
  all_goals
    try obtain ⟨stack,hidden⟩ := ffn rfl
    simp only [Site.transformer,Site.descriptorField,Site.outputField,word] at delta out desc push
    try simp only [word] at stack
    simp only [Site.label,Site.body,Site.pc,atBlock]
    rw [Thread.blockStep_enter lookup]
    first | rw [b100_eval] | rw [b139_eval]
    first
    | simp only [delta,out,desc,push,stack,↓reduceIte,Thread.transfer_call_fn]
    | simp only [delta,out,desc,push,↓reduceIte,Thread.transfer_call_fn]
    refine ⟨?_,?go,?_,?_⟩
    case go => rfl
    · refine ⟨rfl,rfl,rfl,?_,?_,?_⟩
      · first | rfl | exact BitVec.add_comm ..
      · first
        | (have _ := hidden; change (((word v 13).setWidth 32).setWidth 64).setWidth 32 = 11008; rw [hidden]; decide)
        | (change (((word v 12).setWidth 32).setWidth 64).setWidth 32 = 4096; rw [dim]; decide)
      · change (((word v 12).setWidth 32).setWidth 64).setWidth 32 = 4096
        rw [dim]; decide
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem targetAt (s : Site) : (ir π).blocks (s.label+1) = some s.target := by
  cases s <;> rfl

private theorem returnBelow (s : Site) : s.pc.toNat < Memory.userLimit := by
  cases s <;> decide +kernel

def Site.budget : Site → Nat | .attention => 33615928 | .down => 90239032

private theorem paid (s : Site) (v : Regs) (m : KernelData) (layer : Nat) (file q scale : BitVec 64) :
    max 1 (counts s.label).length + ((s.matrix v m layer file q scale).cost+1) ≤ s.budget := by
  cases s <;> simp only [Site.label,Site.matrix,Site.kind,Matrix.cost,Weight.rows,Weight.cols,
    Spec.Llama2c.releaseConfig,Site.budget] <;> decide

/-- Both output projections run the linked matmul and resume at their respective
    residual blocks. RBX holds the output pointer after the return. -/
theorem run (s : Site) {v m layer file q scale} (h : Setup s v m)
    (space : MemoryPre Img.image.code Img.place_matmul m (s.matrix v m layer file q scale)) (mx : MxcsrMasked v) :
    ∃ w n, StepsLe Img.image s.budget
      (atBlock s.label s.body v m) (atBlock (s.label+1) s.target w n) ∧
      word w 4 = word v 4 ∧ Live v w (s.matrix v m layer file q scale).out ∧
      KeptBytes m n (s.matrix v m layer file q scale).writes := by
  obtain ⟨a,site,args,live⟩ := enter s h space
  obtain ⟨w,n,go,sp,kept,frame⟩ := invoke (l := s.matrix v m layer file q scale)
    (pc := s.pc) (m := m) (dispatch := m) (v := v) (a := a) (b := s.label) (body := s.body)
    lookup (targetAt s) site (returnBelow s) args space (MxcsrMasked.of_saved live.controls mx)
  refine ⟨w,n,go.mono (paid ..),sp,?_,frame⟩
  exact ⟨kept.1.trans live.output,kept.2.1.trans live.bp,kept.2.2.1.trans live.r12,
      kept.2.2.2.1.trans live.r13,kept.2.2.2.2.1.trans live.r14,kept.2.2.2.2.2.1.trans live.r15,
      kept.2.2.2.2.2.2.trans live.controls⟩

end ProvableZdr.Llama2c.Compute.Forward.Projection.Layer
