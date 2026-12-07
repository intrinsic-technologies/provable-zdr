import ProvableZdr.Llama2c.MapWeights.Layout
import ProvableZdr.Llama2c.Img.Evals22
import ProvableZdr.Llama2c.Img.Evals23
import ProvableZdr.Llama2c.Img.Evals24
import ProvableZdr.Llama2c.Img.Evals25
import ProvableZdr.Llama2c.Img.Evals26
import ProvableZdr.Llama2c.Img.Evals27
import ProvableZdr.Llama2c.Img.Evals28

namespace ProvableZdr.Llama2c.MapWeights.Family
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Compute.Forward Img.Fn.memory_map_weights
set_option maxRecDepth 12000

def label : Family → Nat
  | .query => 11
  | .key => 14
  | .value => 17
  | .attentionOut => 20
  | .gate => 23
  | .down => 26
  | .up => 29

noncomputable def body : Family → Body KernelData
  | .query => b11 π
  | .key => b14 π
  | .value => b17 π
  | .attentionOut => b20 π
  | .gate => b23 π
  | .down => b26 π
  | .up => b29 π

noncomputable def afterBody : Family → Body KernelData
  | .query => b12 π
  | .key => b15 π
  | .value => b18 π
  | .attentionOut => b21 π
  | .gate => b24 π
  | .down => b27 π
  | .up => b30 π

def destination : Family → Regs → BitVec 64
  | .query => fun v => word v 2
  | .key => fun v => word v 2
  | .value => fun v => word v 2
  | .attentionOut => fun v => word v 0
  | .gate => fun v => word v 2
  | .down => fun v => word v 2
  | .up => fun v => word v 2

def quant : Family → Regs → BitVec 64
  | .query => fun v => word v 1
  | .key => fun v => word v 7
  | .value => fun v => word v 1
  | .attentionOut => fun v => word v 2
  | .gate => fun v => word v 1
  | .down => fun v => word v 1
  | .up => fun v => word v 1

def count : Family → Regs → BitVec 64
  | .query => fun v => word v 6
  | .key => fun v => word v 15
  | .value => fun v => word v 15
  | .attentionOut => fun v => word v 6
  | .gate => fun v => word v 15
  | .down => fun v => word v 15
  | .up => fun v => word v 15

def stride : Family → Regs → BitVec 64
  | .query => fun v => word v 8
  | .key => fun v => word v 9
  | .value => fun v => word v 9
  | .attentionOut => fun v => word v 8
  | .gate => fun v => word v 14
  | .down => fun v => word v 14
  | .up => fun v => word v 14

def limit : Family → Regs → BitVec 64
  | .query => fun v => word v 10
  | .key => fun v => word v 10
  | .value => fun v => word v 7
  | .attentionOut => fun v => word v 7
  | .gate => fun v => word v 8
  | .down => fun v => word v 7
  | .up => fun v => word v 3

def modified : Family → List Nat
  | .query => [0,1,2,19]
  | .key => [0,2,7,19]
  | .value => [0,1,2,19]
  | .attentionOut => [0,1,2,19]
  | .gate => [0,1,2,19]
  | .down => [0,1,2,19]
  | .up => [1,2,6,19]

def scaleValue (f : Family) (v : Regs) :=
  match f with
  | .gate | .down | .up => f.quant v + f.count v
  | _ => f.count v + f.quant v

theorem scaleValue_eq (f : Family) (v : Regs) : f.scaleValue v=f.quant v+f.count v := by
  cases f <;> first | rfl | exact BitVec.add_comm _ _

def store (f : Family) (v : Regs) (m : KernelData) :=
  memStore (memStore m (f.destination v) (f.quant v)) (f.destination v+8) (f.scaleValue v)

structure After (f : Family) (v w : Regs) : Prop where
  destination : f.destination w=f.destination v+16
  quant : f.quant w=f.quant v+f.stride v
  count : f.count w=f.count v
  stride : f.stride w=f.stride v
  limit : f.limit w=f.limit v
  kept : RegistersKeptBut f.modified v w

/-- The seven linked descriptor loops have different register assignments.
    Each iteration writes the two pointers and advances by the tensor size. -/
theorem one (f : Family) (v : Regs) (m : KernelData) (s : Frames)
    (wr : Writable Img.image.code m (f.destination v) 8)
    (ws : Writable Img.image.code m (f.destination v+8) 8) :
    ∃ w, (block f.label f.body v m s).blockStep Img.image =
      .next (if f.destination v+16=f.limit v then block (f.label+1) f.afterBody w (f.store v m) s
        else block f.label f.body w (f.store v m) s) ∧ After f v w := by
  by_cases ends : f.destination v+16=f.limit v
  · simp only [ite_eq_left ends]
    have rev := ends.symm
    cases f
    all_goals
      simp only [destination,limit,word] at wr ws ends rev
      unfold block
      simp only [label,body,afterBody,store,scaleValue,destination,quant,count,word,Thread.blockStep_enter lookup,
        b11_eval,b14_eval,b17_eval,b20_eval,b23_eval,b26_eval,b29_eval,writable_memStore_iff,wr,ws,↓reduceIte,
        cmpSpec_ZF,Bool.not_eq_true',beq_eq_false_iff_ne,ite_eq_right (not_not_intro ends),ite_eq_right (not_not_intro rev),
        Thread.transfer_jump_local,Thread.enter_of_func lookup]
      refine ⟨?_,?step,?_⟩
      case step => rfl
      constructor <;> first | rfl | simp only [modified]; program_kept_but
  · simp only [ite_eq_right ends]
    have rev := Ne.symm ends
    cases f
    all_goals
      simp only [destination,limit,word] at wr ws ends rev
      unfold block
      simp only [label,body,store,scaleValue,destination,quant,count,word,Thread.blockStep_enter lookup,
        b11_eval,b14_eval,b17_eval,b20_eval,b23_eval,b26_eval,b29_eval,writable_memStore_iff,wr,ws,↓reduceIte,
        cmpSpec_ZF,Bool.not_eq_true',beq_eq_false_iff_ne,ite_eq_left ends,ite_eq_left rev,
        Thread.transfer_jump_local,Thread.enter_of_func lookup]
      refine ⟨?_,?step,?_⟩
      case step => rfl
      constructor <;> first | rfl | simp only [modified]; program_kept_but

end ProvableZdr.Llama2c.MapWeights.Family
