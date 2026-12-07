import ProvableZdr.Llama2c.Compute.Forward.Scores
import ProvableZdr.Llama2c.Img.Evals81

namespace ProvableZdr.Llama2c.Compute.Forward.Layers
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
set_option maxRecDepth 18000
set_option maxHeartbeats 900000

def transformer (v : Regs) (m : KernelData) := memLoad m (word v 4+56) 64
def advanced (v : Regs) (m : KernelData) := memStore m (word v 4+176) (memLoad m (word v 4+176) 64+1)

structure Counter (v : Regs) (m : KernelData) (layer : Nat) : Prop where
  range : layer < 32
  frame : Readable m (word v 4) 224
  write : Writable Img.image.code m (word v 4+176) 8
  layerWord : memLoad m (word v 4+176) 64 = BitVec.ofNat 64 layer
  config : Readable m (transformer v m+8) 4
  layers : memLoad m (transformer v m+8) 32 = 32
  separateFrame : Apart m (word v 4+56) 8 (word v 4+176) 8
  separateConfig : Apart m (transformer v m+8) 4 (word v 4+176) 8

structure Next (v w : Regs) (m : KernelData) (layer : Nat) : Prop where
  kept : Keep v w
  count : word w 0 = BitVec.ofNat 64 (layer+1)
  config : word w 7 = transformer v m
  offset : word w 8 = word v 8+memLoad m (word v 4+216) 64
  r9 : w[9] = v[9]
  r11 : w[11] = v[11]
  divisor : w[26] = v[26]

private def lastLayer (i : Nat) :=
  let f := cmpSpec (32 : BitVec 32) ((BitVec.ofNat 64 (i+1)).setWidth 32)
  f.ZF || (f.SF != f.OF)

private theorem branch {i : Nat} (hi : i < 32) : lastLayer i = decide (i+1=32) := by
  have all : ∀ j : Fin 32, lastLayer j.val = decide (j.val+1=32) := by decide +kernel
  exact all ⟨i,hi⟩

private theorem lookup : Img.image.func "forward" = some (ir Img.place_forward) :=
  Image.ofList_func (code := Img.code) Img.namesNodup (e := ⟨Img.Fn.forward.fn,Img.place_forward⟩)
    (i := Img.entries.findIdx (fun e => e.fn.name == "forward")) rfl

/-- Increment the layer counter and inspect the actual transformer configuration.
    The 32nd completion branches to final normalization. Completions 1–31 take
    the layer initialization path. -/
theorem dispatch {v m layer} (p : Counter v m layer) :
    ∃ w, StepsLe Img.image 10 (atBlock 151 (b151 Img.place_forward) v m)
      (if layer+1=32 then atBlock 188 (b188 Img.place_forward) w (advanced v m)
       else atBlock 152 (b152 Img.place_forward) w (advanced v m)) ∧
      Next v w m layer ∧ memLoad (advanced v m) (word v 4+176) 64 = BitVec.ofNat 64 (layer+1) ∧
      KeptBytes m (advanced v m) [(word v 4+176,8)] := by
  let n := advanced v m
  have frame : KeptBytes m n [(word v 4+176,8)] := KeptBytes.store ..
  have read (off len : Nat) (pos : 0<len) (hi : off+len≤224) := (Fits.read (⟨pos,hi⟩ : Fits off len 224) p.frame)
  have stride : Readable m (Value.get 64 v[4]+216) 8 := read 216 8 (by decide) (by decide)
  have index : Readable n (Value.get 64 v[4]+176) 8 := frame.readable (read 176 8 (by decide) (by decide))
  have pointer : Readable n (Value.get 64 v[4]+56) 8 := frame.readable (read 56 8 (by decide) (by decide))
  have config : memLoad n (Value.get 64 v[4]+56) 64 = transformer v m :=
    frame.load pointer.1 (by intro x hx; simp only [List.mem_singleton] at hx; exact hx ▸ p.separateFrame)
  have cfg : Readable n (transformer v m+8) 4 := frame.readable p.config
  have layers : memLoad n (transformer v m+8) 32 = 32 :=
    (frame.load cfg.1 (by intro x hx; simp only [List.mem_singleton] at hx; exact hx ▸ p.separateConfig)).trans p.layers
  have count : memLoad n (Value.get 64 v[4]+176) 64 = BitVec.ofNat 64 (layer+1) := by
    have eq := memLoad_memStore_kernel Img.image.code m (word v 4+176) (by decide) (by decide) (memLoad m (word v 4+176) 64+1) p.write
    change memLoad (advanced v m) (word v 4+176) 64 = _
    exact eq.trans (by rw [p.layerWord,BitVec.ofNat_add]; rfl)
  have go : ∃ w, (atBlock 151 (b151 Img.place_forward) v m).blockStep Img.image = .next
      (if layer+1=32 then atBlock 188 (b188 Img.place_forward) w n else atBlock 152 (b152 Img.place_forward) w n) ∧
      Next v w m layer := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b151_eval]
    have wr : Writable Img.image.code m (Value.get 64 v[4]+176) 8 := p.write
    simp only [n,advanced,word] at index pointer config cfg layers count ⊢
    simp only [stride,wr,index,pointer,config,cfg,layers,count,↓reduceIte]
    have test := branch p.range
    dsimp only [lastLayer] at test
    rw [test]
    by_cases eq : layer+1=32 <;> simp only [eq,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,
      Thread.transfer_jump_local,Thread.enter_of_func lookup]
    all_goals
      refine ⟨?_,?step,?_⟩
      case step => rfl
      exact ⟨by scalar_keep_regs v,by first | rfl | exact congrArg (BitVec.ofNat 64) eq.symm,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨w,step,regs⟩ := go
  exact ⟨w,StepsLe.blockAt lookup step (by decide : max 1 (counts 151).length ≤ 10),regs,count,frame⟩

end ProvableZdr.Llama2c.Compute.Forward.Layers
