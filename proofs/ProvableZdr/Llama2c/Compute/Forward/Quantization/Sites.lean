import ProvableZdr.Llama2c.Compute.Forward.Quantization.Space
import ProvableZdr.Llama2c.Compute.Forward.Scores
import ProvableZdr.Llama2c.Img.Evals54
import ProvableZdr.Llama2c.Img.Evals70
import ProvableZdr.Llama2c.Img.Evals76
import ProvableZdr.Llama2c.Img.Evals78
import ProvableZdr.Llama2c.Img.Evals89

namespace ProvableZdr.Llama2c.Compute.Forward.Quantization
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

inductive Site where
  | qkv | attentionOut | hidden | down | classifier
  deriving DecidableEq

private noncomputable abbrev π := Img.place_forward
private theorem lookup : Img.image.func "forward" = some (ir π) :=
  Image.ofList_func (code := Img.code) Img.namesNodup (e := ⟨Img.Fn.forward.fn,π⟩)
    (i := Img.entries.findIdx (fun e => e.fn.name == "forward")) rfl

def Site.label : Site → Nat | .qkv => 27 | .attentionOut => 99 | .hidden => 130 | .down => 138 | .classifier => 206
noncomputable def Site.body : Site → Body KernelData
  | .qkv => b27 π | .attentionOut => b99 π | .hidden => b130 π | .down => b138 π | .classifier => b206 π
noncomputable def Site.target : Site → Body KernelData
  | .qkv => b28 π | .attentionOut => b100 π | .hidden => b131 π | .down => b139 π | .classifier => b207 π
noncomputable def Site.pc (s : Site) : BitVec 64 := π.pc code (match s with
  | .qkv => 226 | .attentionOut => 684 | .hidden => 857 | .down => 916 | .classifier => 1243)

def Site.caller (s : Site) (v : Regs) (m : KernelData) := match s with
  | .classifier => m | _ => memStore m (word v 4+8) ((word v 9).setWidth 32)
def Site.spills (s : Site) (v : Regs) : List Range := match s with
  | .classifier => [] | _ => [(word v 4+8,4)]
def Site.setupWrites (s : Site) (v : Regs) := s.spills v ++ [(word v 4-8,8)]

def Site.length : Site → Nat | .down => 11008 | _ => 4096
def Site.lengthArg (s : Site) (v : Regs) (m : KernelData) := match s with
  | .down => memLoad m (word v 4+272) 32 | .classifier => memLoad m (word v 4+92) 32 | _ => (word v 12).setWidth 32
def Site.descriptor (s : Site) (v : Regs) (m : KernelData) :=
  memLoad m (word v 4 + (match s with | .down => 224 | _ => 112)) 64
def Site.input (s : Site) (v : Regs) (m : KernelData) := match s with
  | .attentionOut => memLoad m (word v 3+144) 64 | .down => word v 5 | .classifier => word v 14 | _ => word v 3
def Site.layout (s : Site) (v : Regs) (m : KernelData) (q scales : BitVec 64) : Layout :=
  ⟨word v 4,s.input v m,s.descriptor v m,q,scales,s.length⟩

structure Setup (s : Site) (v : Regs) (m : KernelData) : Prop where
  stack : Readable m (word v 4) 276
  size : s.lengthArg v m = BitVec.ofNat 32 s.length
  spill : s ≠ .classifier → Writable Img.image.code m (word v 4+8) 4
  attention : s = .attentionOut → Readable m (word v 3+144) 8

def Site.bp (s : Site) (v : Regs) (m : KernelData) := match s with
  | .qkv => s.descriptor v m | .classifier => (s.lengthArg v m).setWidth 64 | _ => word v 5
def Site.r13 (s : Site) (v : Regs) (m : KernelData) := match s with
  | .down => (s.lengthArg v m).setWidth 64 | _ => word v 13
def Site.r15 (s : Site) (v : Regs) (m : KernelData) := match s with
  | .qkv => word v 15 | _ => s.descriptor v m

structure Live (s : Site) (v w : Regs) (m : KernelData) : Prop where
  bx : word w 3 = word v 3
  bp : word w 5 = s.bp v m
  width : word w 12 = word v 12
  r13 : word w 13 = s.r13 v m
  x : word w 14 = word v 14
  r15 : word w 15 = s.r15 v m
  controls : savedControls w = savedControls v

theorem Site.spillFrame (s : Site) (v : Regs) (m : KernelData) : KeptBytes m (s.caller v m) (s.spills v) := by
  cases s <;> first | exact KeptBytes.store .. | exact KeptBytes.refl ..

private theorem enter (s : Site) {v m q scales} (h : Setup s v m)
    (p : Space Img.image.code Img.place_quantize m (s.layout v m q scales)) :
    ∃ a, (atBlock s.label s.body v m).blockStep Img.image = .ofOption
      (Thread.enterFn Img.image "quantize" a (memStore (s.caller v m) (word v 4-8) s.pc)
        [.call "forward" (s.label+1) (some ⟨64,s.pc⟩)]) ∧
      Arguments a (s.layout v m q scales) ∧ Live s v a m := by
  have rd (off len : Nat) (pos : 0<len) (ending : off+len≤276) := (⟨pos,ending⟩ : Fits off len 276).read h.stack
  have desc : Readable m (Value.get 64 v[4]+112) 8 := rd 112 8 (by decide) (by decide)
  have descDown : Readable m (Value.get 64 v[4]+224) 8 := rd 224 8 (by decide) (by decide)
  have dim : Readable m (Value.get 64 v[4]+92) 4 := rd 92 4 (by decide) (by decide)
  have hidden : Readable m (Value.get 64 v[4]+272) 4 := rd 272 4 (by decide) (by decide)
  have push : Writable Img.image.code (s.caller v m) (Value.get 64 v[4]-8) 8 := (s.spillFrame v m).writable p.push
  have size : ((s.lengthArg v m).setWidth 64).setWidth 32 = BitVec.ofNat 32 s.length := by
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]
    exact h.size
  cases s
  all_goals
    try (have wr := h.spill (by decide); simp only [word] at wr)
    try (have input := h.attention rfl; simp only [word] at input)
    simp only [Site.caller,word] at push
    simp only [Site.label,Site.body,Site.pc,Site.caller,word,atBlock]
    rw [Thread.blockStep_enter lookup]
    first | rw [b27_eval] | rw [b99_eval] | rw [b130_eval] | rw [b138_eval] | rw [b206_eval]
    first
    | simp only [desc,wr,input,push,↓reduceIte,Thread.transfer_call_fn]
    | simp only [desc,wr,descDown,hidden,push,↓reduceIte,Thread.transfer_call_fn]
    | simp only [desc,dim,push,↓reduceIte,Thread.transfer_call_fn]
    refine ⟨?_,?step,?_,?_⟩
    case step => rfl
    · exact ⟨rfl,rfl,rfl,size⟩
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem targetAt (s : Site) : (ir π).blocks (s.label+1) = some s.target := by cases s <;> rfl

private theorem returnBelow (s : Site) : s.pc.toNat < Memory.userLimit := by cases s <;> decide +kernel

/-- Run the complete linked quantize, including the roundf calls and its
    checked return to the appropriate projection site in forward. -/
theorem run (s : Site) {v m q scales} (h : Setup s v m)
    (p : Space Img.image.code Img.place_quantize m (s.layout v m q scales))
    (descriptor : Projection.Outside (s.descriptor v m,16) (s.setupWrites v))
    (group : Projection.Outside (Quantize.groupSize Img.place_quantize,4) (s.setupWrites v))
    (mx : MxcsrMasked v) :
    ∃ w n, StepsLe Img.image (48+3351*(s.length/64)) (atBlock s.label s.body v m) (atBlock (s.label+1) s.target w n) ∧
      word w 4 = word v 4 ∧ Live s v w m ∧
      KeptBytes m n (s.setupWrites v ++ (s.layout v m q scales).writes) ∧
      KeptBytes (s.caller v m) n ([(word v 4-8,8)] ++ (s.layout v m q scales).writes) := by
  let l := s.layout v m q scales
  let k := memStore (s.caller v m) (word v 4-8) s.pc
  obtain ⟨a,site,args,live⟩ := enter s h p
  let c := l.activation a k
  have spill := s.spillFrame v m
  have push : KeptBytes (s.caller v m) k [(word v 4-8,8)] := KeptBytes.store ..
  have frame := spill.trans push
  have sp : c.call.rsp = word v 4-8 := args.sp
  have pc : memLoad k (word v 4-8) 64 = s.pc :=
    memLoad_memStore_kernel Img.image.code _ _ (by decide) (by decide) s.pc (spill.writable p.push)
  have ready : (Quantize.spec Img.image.code Img.place_quantize).pre c a k :=
    ⟨⟨rfl,rfl⟩,p.prepare args frame descriptor group (MxcsrMasked.of_saved live.controls mx) pc (returnBelow s)⟩
  obtain ⟨o,⟨abi,writes,_⟩,resume⟩ := StepsLe.call Quantize.Frozen.contract lookup site ready
  have ret : c.call.ret = s.pc := by unfold Call.ret; rw [sp]; exact pc
  have accept : Frame.accepts (some ⟨64,s.pc⟩) o.tag = true := by rw [abi.1,ret]; simp
  have dest : Thread.enter Img.image "forward" (s.label+1) o.values o.store [] =
      some (atBlock (s.label+1) s.target o.values o.store) := by
    rw [Thread.enter_of_blocks lookup (targetAt s)]; rfl
  have paid := resume _ accept dest
  have footprint : c.footprint = l.writes := by
    change [(c.call.rsp-84,84),(q,s.length),(scales,4*(s.length/64))] = _
    rw [sp]; rfl
  rw [footprint] at writes
  refine ⟨o.values,o.store,paid.mono ?_,?_,?_,frame.trans writes,push.trans writes⟩
  · change max 1 ((counts s.label).length-0)+(24+3351*(s.length/64)+8+1) ≤ _
    cases s <;> decide
  · rw [abi.2.1,sp]; exact BitVec.sub_add_cancel ..
  · have kept := abi.2.2
    exact ⟨kept.1.trans live.bx,kept.2.1.trans live.bp,kept.2.2.1.trans live.width,kept.2.2.2.1.trans live.r13,
      kept.2.2.2.2.1.trans live.x,kept.2.2.2.2.2.1.trans live.r15,kept.2.2.2.2.2.2.trans live.controls⟩

end ProvableZdr.Llama2c.Compute.Forward.Quantization
