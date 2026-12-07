import ProvableZdr.Llama2c.Compute.Division
import ProvableZdr.Llama2c.Compute.Forward.Rope.Angle

namespace ProvableZdr.Llama2c.Compute.Forward.Rope
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
set_option maxRecDepth 16000

noncomputable def baseAddress (π : Placement) := π.pc code 272+8+(π.rel32 code 8).signExtend 64
def headPair (i : Nat) := i % 64
def exponent (mx : BitVec 32) (j : Nat) : BitVec 128 :=
  let numerator := BitVec.ofNat 32 (2*j)
  let x := cvtsi2sSpec 32 32 mx 0 numerator
  let m := mxOr mx (cvtsi2sFlags 32 32 mx 0 numerator)
  divsSpec 32 m x (0x43000000 : BitVec 32)

/-- Divide the even Q/K index by the release head size. The signed division cannot fault
and its remainder is twice a number below 64. -/
theorem headIndex {i : Nat} (hi : i < 2048) :
    let x := BitVec.ofNat 32 (2*i)
    let top := cwdSpec x ++ x
    IdivDefined top (128 : BitVec 32) ∧ (idivResult top (128 : BitVec 32)).2 = BitVec.ofNat 32 (2*headPair i) := by
  have h := idivPositive (by omega : 2*i < 2^31) (by decide : 0 < 128) (by decide : 128 < 2^31)
  exact ⟨h.1, (congrArg Prod.snd h.2).trans (congrArg (BitVec.ofNat 32) (by unfold headPair; omega))⟩

variable {img : Image KernelData} {π : Placement} {m : KernelData}
variable (lookup : img.func "forward" = some (ir π))
include lookup

/-- Exactly 64 possible numerator inputs to the powf exponent on the rotary loop's 2,048 pairs. -/
theorem powerCall {i : Nat} (pair : i < 2048) (v : Regs)
    (index : (word v 13).setWidth 32 = BitVec.ofNat 32 (2*i)) (head : (word v 3).setWidth 32 = 128)
    (mx : MxcsrMasked v) (ro : Readable m (baseAddress π) 4) (base : memLoad m (baseAddress π) 32 = 0x461c4000)
    (stack : Readable m (word v 4+8) 4) (headValue : memLoad m (word v 4+8) 32 = 0x43000000)
    (pushRet : Writable img.code m (word v 4-8) 8) :
    ∃ args, (block 33 (b33 π) v m).blockStep img =
        .ofOption (Thread.enterFn img "powf" args (memStore m (word v 4-8) (π.pc code 279))
          [.call "forward" 34 (some ⟨64,π.pc code 279⟩)]) ∧
      Value.get 128 args[23] = movsLoadSpec 32 (0x461c4000 : BitVec 32) ∧
      Value.get 128 args[24] = exponent (Value.get 32 v[39]) (headPair i) ∧
      headPair i < 64 ∧ word args 4 = word v 4-8 ∧ savedControls args = savedControls v := by
  have ix : (Value.get 64 v[13]).setWidth 32 = _ := index
  have hd : (Value.get 64 v[3]).setWidth 32 = 128 := head
  have masks : (Value.get 32 v[39]).extractLsb' 7 6 = 63 := mx
  have division := headIndex pair
  unfold baseAddress at ro base
  change Readable m (Value.get 64 v[4]+8) 4 at stack
  change memLoad m (Value.get 64 v[4]+8) 32 = _ at headValue
  change Writable img.code m (Value.get 64 v[4]-8) 8 at pushRet
  unfold block
  rw [Thread.blockStep_enter lookup,b33_eval]
  dsimp only
  simp only [ro,base,ix,hd,division.1,division.2,masks,stack,headValue,pushRet,↓reduceIte,Thread.transfer_call_fn]
  refine ⟨?_,?step,?_⟩
  case step => rfl
  exact ⟨rfl,rfl,Nat.mod_lt _ (by decide),rfl,savedControls_mxOr2 rfl rfl⟩

end ProvableZdr.Llama2c.Compute.Forward.Rope
