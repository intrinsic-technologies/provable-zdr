import ProvableZdr.Llama2c.Main.BuildTransformer.Expiry

namespace ProvableZdr.Llama2c.Composition.Startup
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Concrete CallLegs

/-- Parser memory and FILE facts before restoring the independently delivered
    timer notifications to the terminal native thread. -/
structure ParsedMemory (l : Launch) (ds : List Decision) (H : Mallocng.HeapState) (z : KernelState) : Prop where
  slot : ParsedSlot l ds H z
  stdio : StdioInv l z H
  shutdown : ExitReads z.external
  tid : memLoad z.external 0x4180a8 32 = BitVec.ofNat 32 l.tid.val

private theorem ParsedMemory.expire {l ds H z file timer st} (dl tm)
    (h : ParsedMemory l ds H z) (found : z.external.openFiles.openFiles.get? file = some timer)
    (target : timer.target = .timerfd st) :
    ParsedMemory l ds H {z with external := expiredKernel z.external file st dl tm} := by
  let s := h.slot
  exact ⟨⟨localsAfterExpiry s.toMainLocalsMem file st dl tm,
    s.steps,s.mx,s.checkpoint,s.tokenizer,s.freeFd,s.unmapped,s.modelUnmapped,s.zero,s.noHeapSinceLaunch,
    ⟨s.noOutput.sink,s.noOutput.stdout,s.noOutput.stderr⟩,s.settings,s.unit,s.inodesUnmapped,s.singleSpace,s.space⟩,
    stdioAfterExpiry dl tm h.stdio found target,
    ⟨h.shutdown.fini,h.shutdown.weak,h.shutdown.lock,h.shutdown.tid,h.shutdown.flag⟩,h.tid⟩

theorem ParsedMemory.atActual {l ds H} {m k : KernelData} (z : KernelState)
    (times : TimersExpired m k) (h : ParsedMemory l ds H {z with external := m}) :
    ParsedMemory l ds H {z with external := k} := by
  induction times with
  | refl => exact h
  | expire tm found target armed rest ih => exact ih (h.expire _ tm found target)

end ProvableZdr.Llama2c.Composition.Startup
