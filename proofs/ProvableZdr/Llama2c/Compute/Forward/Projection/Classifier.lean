import ProvableZdr.Llama2c.Compute.Forward.Projection.Memory
import ProvableZdr.Llama2c.Compute.Forward.Scores
import ProvableZdr.Llama2c.Compute.Matmul.Frozen
import ProvableZdr.Llama2c.Img.Evals90

namespace ProvableZdr.Llama2c.Compute.Forward.Projection.Classifier
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
set_option maxRecDepth 20000

private noncomputable abbrev π := Img.place_forward
private theorem lookup : Img.image.func "forward" = some (ir π) :=
  Image.ofList_func (code := Img.code) Img.namesNodup (e := ⟨Img.Fn.forward.fn,π⟩)
    (i := Img.entries.findIdx (fun e => e.fn.name == "forward")) rfl

def transformer (v : Regs) (m : KernelData) := memLoad m (word v 4+56) 64

def matrix (v : Regs) (m : KernelData) (file q scale : BitVec 64) : Matrix :=
  ⟨.classifier,0,file,q,scale,word v 15,memLoad m (transformer v m+128) 64,
    memLoad m (transformer v m+240) 64,word v 4⟩

structure Setup (v : Regs) (m : KernelData) : Prop where
  frame : Readable m (word v 4+56) 8
  logits : Readable m (transformer v m+240) 8
  weight : Readable m (transformer v m+128) 8
  config : Readable m (transformer v m+20) 4
  vocab : memLoad m (transformer v m+20) 32 = 32000
  dim : (word v 5).setWidth 32 = 4096

/-- RBX receives the logits pointer at the call; the epilogue returns it in RAX. -/
structure Live (v w : Regs) (out : BitVec 64) : Prop where
  logits : word w 3 = out
  bp : word w 5 = word v 5
  r12 : word w 12 = word v 12
  r13 : word w 13 = word v 13
  r14 : word w 14 = word v 14
  r15 : word w 15 = word v 15
  controls : savedControls w = savedControls v

private theorem enter {v m file q scale} (h : Setup v m)
    (space : MemoryPre Img.image.code Img.place_matmul m (matrix v m file q scale)) :
    ∃ a, (atBlock 207 (b207 π) v m).blockStep Img.image = .ofOption
      (Thread.enterFn Img.image "matmul" a (memStore m (word v 4-8) (π.pc code 1251))
        [.call "forward" 208 (some ⟨64,π.pc code 1251⟩)]) ∧
      Arguments (matrix v m file q scale) a ∧ Live v a (matrix v m file q scale).out := by
  obtain ⟨frame,logits,weight,config,vocab,dim⟩ := h
  have push : Writable Img.image.code m (word v 4-8) 8 := space.push
  simp only [word,transformer] at frame logits weight config push
  unfold atBlock
  rw [Thread.blockStep_enter lookup,b207_eval]
  simp only [frame,logits,weight,config,push,↓reduceIte,Thread.transfer_call_fn]
  refine ⟨?_,?go,?_,?_⟩
  case go => rfl
  · refine ⟨rfl,rfl,rfl,rfl,?_,?_⟩
    · change (((word v 5).setWidth 32).setWidth 64).setWidth 32 = 4096
      rw [dim]; decide
    · change ((memLoad m (transformer v m+20) 32).setWidth 64).setWidth 32 = 32000
      rw [vocab]; decide
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The frozen final 32,000 × 4,096 projection, from the call preparation to
    its actual hardware return in forward block 208. -/
theorem run {v m file q scale} (h : Setup v m)
    (space : MemoryPre Img.image.code Img.place_matmul m (matrix v m file q scale)) (mx : MxcsrMasked v) :
    ∃ w n, StepsLe Img.image 262624055 (atBlock 207 (b207 π) v m) (atBlock 208 (b208 π) w n) ∧
      word w 4 = word v 4 ∧ Live v w (matrix v m file q scale).out ∧
      KeptBytes m n (matrix v m file q scale).writes := by
  let l := matrix v m file q scale
  let pc := π.pc code 1251
  let pushed := memStore m (l.sp-8) pc
  obtain ⟨a,go,args,live⟩ := enter h space
  let c := l.activation a pushed
  have retSp : c.call.rsp = l.sp-8 := args.sp
  have ret : c.call.ret = pc := by
    unfold Call.ret; rw [retSp]
    exact memLoad_memStore_kernel Img.image.code m (l.sp-8) (by decide) (by decide) pc space.push
  have ready : (Matmul.spec Img.image.code Img.place_matmul).pre c a pushed :=
    ⟨⟨rfl,rfl⟩,prepare space args (MxcsrMasked.of_saved live.controls mx) (by decide +kernel)⟩
  obtain ⟨o,⟨abi,frame,_⟩,resume⟩ := StepsLe.call Matmul.Frozen.contract lookup go ready
  have accept : Frame.accepts (some ⟨64,pc⟩) o.tag = true := by rw [abi.1,ret]; simp
  have next : Thread.enter Img.image "forward" 208 o.values o.store [] =
      some (atBlock 208 (b208 π) o.values o.store) := by rw [Thread.enter_of_func lookup]; rfl
  have steps := resume _ accept next
  have budget : Matmul.bound c = 262624046 := by
    simp [Matmul.bound,Matmul.perRow,c,l,Matrix.activation,Matmul.Activation.buffers,matrix,Weight.cols,Weight.rows,Spec.Llama2c.releaseConfig]
  have pushedFrame : KeptBytes m pushed [(l.sp-8,8)] := KeptBytes.store ..
  have footprint : c.footprint = [(l.bottom,120),(l.out,128000)] := by
    change [(c.call.rsp-120,120),(word a 7,128000)] = _
    rw [retSp,args.dst]; rfl
  rw [footprint] at frame
  have kept := abi.2.2
  refine ⟨o.values,o.store,steps.mono ?_,?_,?_,pushedFrame.trans frame⟩
  · change max 1 ((counts 207).length - 0) + (Matmul.bound c + 1) ≤ _
    rw [budget]; decide
  · rw [abi.2.1,retSp]; exact BitVec.sub_add_cancel ..
  · exact ⟨kept.1.trans live.logits,kept.2.1.trans live.bp,kept.2.2.1.trans live.r12,
      kept.2.2.2.1.trans live.r13,kept.2.2.2.2.1.trans live.r14,kept.2.2.2.2.2.1.trans live.r15,
      kept.2.2.2.2.2.2.trans live.controls⟩

end ProvableZdr.Llama2c.Compute.Forward.Projection.Classifier
