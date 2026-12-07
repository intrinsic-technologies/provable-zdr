import ProvableZdr.Llama2c.Compute.Forward.Scores.Store
import ProvableZdr.Llama2c.Compute.Forward.Rope.Position
import ProvableZdr.Llama2c.Img.Evals60
import ProvableZdr.Llama2c.Img.Evals61

namespace ProvableZdr.Llama2c.Compute.Forward.Scores
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Prelude.Execution.CallingConvention (mxcsrControlBits)
set_option maxRecDepth 18000

def rowIndex (v : Regs) (m : KernelData) (head : Nat) :=
  BitVec.ofNat 64 (128*head)+memLoad m (word v 4+128) 64

structure Selection (v w : Regs) (m : KernelData) (head : Nat) : Prop where
  width : w[3]=v[3]
  stack : w[4]=v[4]
  row : word w 5=word v 1
  r8 : w[8]=v[8]
  bytes : w[9]=v[9]
  score : word w 10=word v 1
  keys : word w 11=memLoad m (word v 7+248) 64
  index : word w 12=rowIndex v m head
  stop : word w 13=word v 1+(memLoad m (word v 4+144) 64 <<< 2)
  headCursor : w[14]=v[14]
  query : w[15]=v[15]
  df : w[22]=v[22]
  divisor : divisorBits w=0x43000000
  controls : savedControls w=savedControls v

private theorem divide (h : Fin 32) :
    let x := (BitVec.ofNat 64 h.val).setWidth 32
    let num := cwdSpec x ++ x
    IdivDefined num (1 : BitVec 32) ∧ ((idivResult num (1 : BitVec 32)).1*128).signExtend 64=BitVec.ofNat 64 (128*h.val) := by
  have all : ∀ i : Fin 32,
      let x := (BitVec.ofNat 64 i.val).setWidth 32
      let num := cwdSpec x ++ x
      IdivDefined num (1 : BitVec 32) ∧ ((idivResult num (1 : BitVec 32)).1*128).signExtend 64=BitVec.ofNat 64 (128*i.val) := by decide +kernel
  exact all h

variable {img : Image KernelData} {π : Placement} (lookup : img.func "forward"=some (ir π))
include lookup

/-- Select the current head's first key row. On the release shape, all
    32 heads divide by one and conversion of the width produces +128.0f. -/
theorem selectKey {v : Regs} {m head} (range : head<32) (number : word v 2=BitVec.ofNat 64 head)
    (width : word v 3=128) (stack : Readable m (word v 4) 152) (keys : Readable m (word v 7+248) 8)
    (one : memLoad m (word v 4+140) 32=1) (ctrl : mxcsrControlBits (Value.get 32 v[39])=mxcsrControlBits 0x1f80) :
    ∃ w, StepsLe img 24 (atBlock 47 (b47 π) v m) (atBlock 48 (b48 π) w m) ∧ Selection v w m head := by
  have slot (off n : Nat) (fit : Fits off n 152) := fit.read stack
  have d : Readable m (word v 4+140) 4 := slot 140 4 ⟨by decide,by decide⟩
  have layer : Readable m (word v 4+128) 8 := slot 128 8 ⟨by decide,by decide⟩
  have total : Readable m (word v 4+144) 8 := slot 144 8 ⟨by decide,by decide⟩
  have mask := Rope.maskedControl ctrl
  obtain ⟨ok,index⟩ := divide ⟨head,range⟩
  have fp : movsStoreSpec 32 (cvtsi2sSpec 32 32 (Value.get 32 v[39]) 0 128)=0x43000000 :=
    (Rope.positionAt (p:=128) ctrl (by decide)).trans (by decide +kernel)
  let flags := testFlags ((128 : BitVec 64).setWidth 32 &&& (128 : BitVec 64).setWidth 32)
  have branch : (flags.ZF.getD false || flags.SF.getD false != flags.OF.getD false)=false := by decide
  dsimp only [flags] at branch
  have go : ∃ w, (atBlock 47 (b47 π) v m).blockStep img=.next (atBlock 48 (b48 π) w m) ∧ Selection v w m head := by
    simp only [word] at number width d layer total keys one
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b47_eval]
    extract_lets
    simp only [mask,number,width,keys,d,layer,total,one,ok,and_self,branch,Bool.false_eq_true,↓reduceIte,
      Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?move,?_⟩
    case move => rfl
    refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl,?_,savedControls_mxOr rfl rfl⟩
    · exact congrArg (·+memLoad m (word v 4+128) 64) index
    · change movsStoreSpec 32 (cvtsi2sSpec 32 32 (Value.get 32 v[39]) 0 ((Value.get 64 v[3]).setWidth 32))=_
      rw [width]; exact fp
  obtain ⟨w,step,post⟩ := go
  exact ⟨w,StepsLe.blockAt lookup step (by decide : max 1 (counts 47).length≤24),post⟩

end ProvableZdr.Llama2c.Compute.Forward.Scores
