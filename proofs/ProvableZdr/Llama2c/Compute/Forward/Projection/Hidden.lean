import ProvableZdr.Llama2c.Compute.Forward.Projection.Invoke
import ProvableZdr.Llama2c.Img.Evals77

namespace ProvableZdr.Llama2c.Compute.Forward.Projection.Hidden
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
set_option maxRecDepth 18000
set_option maxHeartbeats 900000

inductive Site where
  | gate | up

private noncomputable abbrev π := Img.place_forward
private theorem lookup : Img.image.func "forward" = some (ir π) :=
  Image.ofList_func (code := Img.code) Img.namesNodup (e := ⟨Img.Fn.forward.fn,π⟩)
    (i := Img.entries.findIdx (fun e => e.fn.name == "forward")) rfl

def Site.label : Site → Nat | .gate => 131 | .up => 132
noncomputable def Site.body : Site → Body KernelData | .gate => b131 π | .up => b132 π
noncomputable def Site.target : Site → Body KernelData | .gate => b132 π | .up => b133 π
noncomputable def Site.pc : Site → BitVec 64 | .gate => π.pc code 868 | .up => π.pc code 877

/-- The gate call saves the input descriptor for the subsequent up call. -/
def Site.caller (s : Site) (v : Regs) (m : KernelData) := match s with
  | .gate => memStore m (word v 4+112) (word v 15) | .up => m

def Site.spills (s : Site) (v : Regs) : List Range := match s with
  | .gate => [(word v 4+112,8)] | .up => []

def Site.base (s : Site) (v : Regs) (m : KernelData) := match s with
  | .gate => memLoad m (word v 4+56) 64 | .up => word v 3

def Site.offset (s : Site) (v : Regs) (m : KernelData) := match s with
  | .gate => memLoad m (word v 4+208) 64 | .up => word v 13

def Site.input (s : Site) (v : Regs) (m : KernelData) := match s with
  | .gate => word v 15 | .up => memLoad m (word v 4+112) 64

def Site.kind : Site → Weight | .gate => .gate | .up => .up
def Site.weightField : Site → BitVec 64 | .gate => 96 | .up => 112
def Site.outputField : Site → BitVec 64 | .gate => 160 | .up => 168

def Site.matrix (s : Site) (v : Regs) (m : KernelData) (layer : Nat) (file q scale : BitVec 64) : Matrix :=
  ⟨s.kind,layer,file,q,scale,s.input v m,
    memLoad (s.caller v m) (s.base v m+s.weightField) 64 + s.offset v m,
    memLoad (s.caller v m) (s.base v m+s.outputField) 64,word v 4⟩

structure Setup (s : Site) (v : Regs) (m : KernelData) : Prop where
  stack : Readable m (word v 4) 276
  hidden : memLoad m (word v 4+272) 32 = 11008
  model : (word v 12).setWidth 32 = 4096
  output : Readable m (s.base v m+s.outputField) 8
  weights : Readable m (s.base v m+s.weightField) 8
  spill : s = .gate → Writable Img.image.code m (word v 4+112) 8

structure Live (s : Site) (v w : Regs) (m : KernelData) (out : BitVec 64) : Prop where
  bx : word w 3 = (match s with | .gate => s.base v m | .up => 11008)
  bp : word w 5 = (match s with | .gate => out | .up => word v 5)
  width : word w 12 = word v 12
  offset : word w 13 = s.offset v m
  x : word w 14 = word v 14
  r15 : word w 15 = (match s with | .gate => word v 15 | .up => out)
  controls : savedControls w = savedControls v

private theorem enter (s : Site) {v m layer file q scale} (h : Setup s v m)
    (p : MemoryPre Img.image.code Img.place_matmul (s.caller v m) (s.matrix v m layer file q scale)) :
    ∃ a, (atBlock s.label s.body v m).blockStep Img.image = .ofOption
      (Thread.enterFn Img.image "matmul" a (memStore (s.caller v m) (word v 4-8) s.pc)
        [.call "forward" (s.label+1) (some ⟨64,s.pc⟩)]) ∧
      Arguments (s.matrix v m layer file q scale) a ∧ Live s v a m (s.matrix v m layer file q scale).out := by
  have rd (off n : Nat) (pos : 0<n) (end_ : off+n≤276) := (⟨pos,end_⟩ : Fits off n 276).read h.stack
  have stackBase : Readable m (word v 4+56) 8 := rd 56 8 (by decide) (by decide)
  have delta : Readable m (word v 4+208) 8 := rd 208 8 (by decide) (by decide)
  have input : Readable m (word v 4+112) 8 := rd 112 8 (by decide) (by decide)
  have dim : Readable m (word v 4+272) 4 := rd 272 4 (by decide) (by decide)
  have push : Writable Img.image.code (s.caller v m) (word v 4-8) 8 := p.push
  have frame : KeptBytes m (s.caller v m) (s.spills v) := by
    cases s
    · exact KeptBytes.store ..
    · exact KeptBytes.refl ..
  have out := frame.readable h.output
  have weights := frame.readable h.weights
  have hidden := h.hidden
  have model := h.model
  cases s
  all_goals
    try (have spill := h.spill rfl; simp only [word] at spill)
    simp only [Site.caller,Site.base,Site.weightField,Site.outputField,word] at out weights push
    simp only [word] at stackBase delta input dim hidden model
    simp only [Site.label,Site.body,Site.pc,Site.caller,atBlock,word]
    rw [Thread.blockStep_enter lookup]
    first | rw [b131_eval] | rw [b132_eval]
    first
    | simp only [stackBase,delta,dim,spill,out,weights,push,↓reduceIte,Thread.transfer_call_fn]
    | simp only [input,dim,out,weights,push,↓reduceIte,Thread.transfer_call_fn]
    refine ⟨?_,?step,?_,?_⟩
    case step => rfl
    · refine ⟨rfl,rfl,rfl,rfl,?_,?_⟩
      · change (((Value.get 64 v[12]).setWidth 32).setWidth 64).setWidth 32 = 4096
        rw [model]; decide
      · change ((memLoad m (Value.get 64 v[4]+272) 32).setWidth 64).setWidth 32 = 11008
        rw [hidden]; decide
    · refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
      first | rfl | (change (memLoad m (Value.get 64 v[4]+272) 32).setWidth 64 = 11008; rw [hidden]; decide)

private theorem targetAt (s : Site) : (ir π).blocks (s.label+1) = some s.target := by cases s <;> rfl

private theorem returnBelow (s : Site) : s.pc.toNat < Memory.userLimit := by cases s <;> decide +kernel

/-- Both 11,008-by-4,096 FFN projections execute the linked matmul. The gate
    saves the input descriptor and returns the first hidden vector in RBP. The up
    projection returns the second vector in R15 and the hidden dimension in RBX. -/
theorem run (s : Site) {v m layer file q scale} (h : Setup s v m)
    (p : MemoryPre Img.image.code Img.place_matmul (s.caller v m) (s.matrix v m layer file q scale)) (mx : MxcsrMasked v) :
    ∃ w n, StepsLe Img.image 90342720 (atBlock s.label s.body v m) (atBlock (s.label+1) s.target w n) ∧
      word w 4 = word v 4 ∧ Live s v w m (s.matrix v m layer file q scale).out ∧
      KeptBytes m n (s.spills v ++ (s.matrix v m layer file q scale).writes) ∧
      KeptBytes (s.caller v m) n (s.matrix v m layer file q scale).writes := by
  obtain ⟨a,site,args,live⟩ := enter s h p
  obtain ⟨w,n,go,sp,kept,frame⟩ := invoke (l := s.matrix v m layer file q scale)
    (pc := s.pc) (m := s.caller v m) (dispatch := m) (v := v) (a := a) (b := s.label) (body := s.body)
    lookup (targetAt s) site (returnBelow s) args p (MxcsrMasked.of_saved live.controls mx)
  have prep : KeptBytes m (s.caller v m) (s.spills v) := by
    cases s
    · exact KeptBytes.store ..
    · exact KeptBytes.refl ..
  refine ⟨w,n,go.mono ?_,sp,?_,prep.trans frame,frame⟩
  · cases s <;> simp only [Site.label,Site.matrix,Site.kind,Matrix.cost,Weight.rows,Weight.cols,
      Spec.Llama2c.releaseConfig] <;> decide
  · cases s <;> exact ⟨kept.1.trans live.bx,kept.2.1.trans live.bp,kept.2.2.1.trans live.width,
      kept.2.2.2.1.trans live.offset,kept.2.2.2.2.1.trans live.x,kept.2.2.2.2.2.1.trans live.r15,
      kept.2.2.2.2.2.2.trans live.controls⟩

end ProvableZdr.Llama2c.Compute.Forward.Projection.Hidden
