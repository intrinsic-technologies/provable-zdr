import ProvableZdr.Llama2c.ChatLoop.AllocatorReply
import ProvableZdr.Llama2c.ChatLoop.FreeReceipt
import ProvableZdr.Mallocng.ScratchDepth.Interior.AllocatorRestart
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Free

namespace ProvableZdr.Llama2c.ChatLoop
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng

/-- The tail-jumped free uses the original caller's stack. Its instruction
    observations, stack bound, anonymous protection and restart all refer to
    that invocation, for both the encode and chat free paths. -/
theorem tailFreeInterior {l : Launch} {ds c outer H tp keep rule x}
    (pre : (freeSpec rule).pre ⟨c,heapEnv l,H,tp,keep⟩ c.args c.mem)
    (ag : Agrees Img.instrs.lifting x)
    (run : Running x l.tid (⟨"free",0,0,⟨c.args,Img.Fn.free.b0 Img.place_free,c.mem⟩,outer⟩ : Thread KernelData))
    (alone : OnlyTask x.machine l.tid) (floor : 0x401100 ≤ (reg x.machine .rsp).toNat)
    (kernel : KernelFacts l x.machine) :
    ScratchDepth.Interior.Observe.Facts l ds x outer ∧
      ScratchDepth.Interior.NativeReturn l ds x outer (freeSpec rule) ⟨c,heapEnv l,H,tp,keep⟩ ∧ AllocatorPhysical l ds x outer := by
  let t : Thread KernelData := ⟨"free",0,0,⟨c.args,Img.Fn.free.b0 Img.place_free,c.mem⟩,outer⟩
  have store : c.mem = x.machine.external := (ScratchDepth.Interior.running_relation ag run).store
  have enter : Thread.enterFn Img.image "free" c.args c.mem outer = some t := rfl
  obtain ⟨_,_,staged,_,_⟩ := kernel.staged
  exact freeAtEntry rule l ds x outer ⟨c,heapEnv l,H,tp,keep⟩ c.args t
    (store ▸ pre) (store ▸ enter) ag run alone floor kernel.socketAbsent staged.zombies

end ProvableZdr.Llama2c.ChatLoop
