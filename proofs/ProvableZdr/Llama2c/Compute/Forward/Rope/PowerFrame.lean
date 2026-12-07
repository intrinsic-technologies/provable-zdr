import ProvableZdr.Llama2c.Compute.Forward.Rope.Powf.Machine

namespace ProvableZdr.Llama2c.Compute.Forward.Rope
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

private def atGpr (t : Thread KernelData) (g : Nat) : BitVec 64 :=
  if h : g < t.cursor.size then Value.get 64 t.cursor.scope[g] else 0

/-- The integer work in block 33 leaves every callee-saved GPR untouched. -/
theorem powerSavedGpr {img : Image KernelData} {π σ : Placement}
    (lookup : img.func "forward" = some (ir π)) (pow : img.func "powf" = some (Img.Fn.powf.ir σ))
    {m n : KernelData} {v a : Regs} {k : List (Frame KernelData)} {i : Nat} (pair : i < 2048)
    (ix : (Value.get 64 v[13]).setWidth 32 = BitVec.ofNat 32 (2*i)) (hd : (Value.get 64 v[3]).setWidth 32 = 128)
    (mask : (Value.get 32 v[39]).extractLsb' 7 6 = 63) (ro : Readable m (baseAddress π) 4)
    (stack : Readable m (Value.get 64 v[4]+8) 4) (pushRet : Writable img.code m (Value.get 64 v[4]-8) 8)
    (g : Nat) (hg : g ∈ [3,5,12,13,14,15]) (size : g < Reg.count)
    (call : (block 33 (b33 π) v m).blockStep img = .ofOption (Thread.enterFn img "powf" a n k)) :
    word a g size = word v g size := by
  have entryPow : (Img.Fn.powf.ir σ).blocks (Img.Fn.powf.ir σ).entry = some (Img.Fn.powf.b0 σ) := rfl
  unfold block at call
  unfold baseAddress at ro
  rw [Thread.blockStep_enter lookup,b33_eval] at call
  dsimp only at call
  simp only [ro,ix,hd,(headIndex pair).1,mask,stack,pushRet,↓reduceIte,Thread.transfer_call_fn,
    Thread.enterFn_of_func pow,Thread.enter_of_func pow,entryPow] at call
  have eq := Thread.Outcome.next.inj call
  have gpr := (congrArg (fun t : Thread KernelData => atGpr t g) eq).symm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> exact gpr

/-- Block 33 leaves the pointer to the cosine output in R15 when pushing the powf call. -/
theorem powerKeepsR15 {img : Image KernelData} {π σ : Placement}
    (lookup : img.func "forward" = some (ir π)) (pow : img.func "powf" = some (Img.Fn.powf.ir σ))
    {m n : KernelData} {v a : Regs} {k : List (Frame KernelData)} {i : Nat} (pair : i < 2048)
    (ix : (Value.get 64 v[13]).setWidth 32 = BitVec.ofNat 32 (2*i)) (hd : (Value.get 64 v[3]).setWidth 32 = 128)
    (mask : (Value.get 32 v[39]).extractLsb' 7 6 = 63) (ro : Readable m (baseAddress π) 4)
    (stack : Readable m (Value.get 64 v[4]+8) 4) (pushRet : Writable img.code m (Value.get 64 v[4]-8) 8)
    (call : (block 33 (b33 π) v m).blockStep img = .ofOption (Thread.enterFn img "powf" a n k)) :
    word a 15 = word v 15 :=
  powerSavedGpr lookup pow pair ix hd mask ro stack pushRet 15 (by decide) (by decide) call

/-- The divide, multiply, address calculations and the second call retain the same GPRs. -/
theorem sincosSavedGpr {img : Image KernelData} {π σ : Placement}
    (lookup : img.func "forward" = some (ir π)) (trig : img.func "sincosf" = some (Img.Fn.sincosf.ir σ))
    {m n : KernelData} {v a : Regs} {k : List (Frame KernelData)}
    (mask : (Value.get 32 v[39]).extractLsb' 7 6 = 63) (one : Readable m (Value.get 64 v[4]+32) 4)
    (position : Readable m (Value.get 64 v[4]+24) 4) (pushRet : Writable img.code m (Value.get 64 v[4]-8) 8)
    (g : Nat) (hg : g ∈ [3,5,12,13,14,15]) (size : g < Reg.count)
    (call : (block 34 (b34 π) v m).blockStep img = .ofOption (Thread.enterFn img "sincosf" a n k)) :
    word a g size = word v g size := by
  have entry : (Img.Fn.sincosf.ir σ).blocks (Img.Fn.sincosf.ir σ).entry = some (Img.Fn.sincosf.b0 σ) := rfl
  unfold block at call
  rw [Thread.blockStep_enter lookup,b34_eval] at call
  dsimp only at call
  simp only [one,position,pushRet,mask,↓reduceIte,Thread.transfer_call_fn,Thread.enterFn_of_func trig,
    Thread.enter_of_func trig,entry] at call
  have eq := Thread.Outcome.next.inj call
  have gpr := (congrArg (fun t : Thread KernelData => atGpr t g) eq).symm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> exact gpr

end ProvableZdr.Llama2c.Compute.Forward.Rope
