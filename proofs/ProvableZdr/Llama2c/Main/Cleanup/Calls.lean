import ProvableZdr.Llama2c.Main.Cleanup.Slots
import ProvableZdr.Llama2c.Main.LegPlans.Cleanup
import ProvableZdr.Llama2c.CallLegs.LinkedReentry

namespace ProvableZdr.Llama2c.Main.Cleanup

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.Platform LinuxUserProofs.VM
open Spec Composition Composition.Concrete

namespace Cleanup

def source : LegPlans.Cleanup → Cut
  | .sampler => .chatBack
  | .tokenizer => .samplerFreed
  | .transformer => .tokenizerFreed

def target : LegPlans.Cleanup → Cut
  | .sampler => .freeSampler
  | .tokenizer => .freeTokenizer
  | .transformer => .freeTransformer

def argument (k : LegPlans.Cleanup) (v : Regs) (m : KernelData) : BitVec 64 :=
  match k with
  | .sampler => memLoad m (word v 4+56) 64
  | .tokenizer => word v 5
  | .transformer => word v 3

noncomputable def before (k : LegPlans.Cleanup) (v : Regs) (m : KernelData) : Thread KernelData :=
  match k with
  | .sampler => LegPlans.bodyAt 26 (Img.Fn.main.b26 Img.place_main) v m []
  | .tokenizer => LegPlans.bodyAt 28 (Img.Fn.main.b28 Img.place_main) v m []
  | .transformer => LegPlans.bodyAt 29 (Img.Fn.main.b29 Img.place_main) v m []

theorem start (k : LegPlans.Cleanup) (s : KernelState) :
    let c := source k
    let v := argsOf (Machine.ThreadContext.capture s)
    Thread.enter Img.image c.block.1 c.block.2 v s.external [] = some (before k v s.external) := by
  cases k <;> apply Thread.enter_of_blocks ProvableZdr.Llama2c.Main.lookup rfl

end Cleanup
end ProvableZdr.Llama2c.Main.Cleanup
