import LinuxUserProofs.Step.Tasks
import ProvableZdr.Gate.CryptoBridge.Observation
import ProvableZdr.Gate.CryptoBridge.Return

namespace ProvableZdr.Gate.CryptoBridge

open X86 X86.Machine X86.UserProcess LinuxUser LinuxUserProofs

/-- The process returned in user mode at the caller RIP/RSP, with its actual EAX. -/
theorem Done.caller {tid b watch r k} (h : Done tid b watch r k) :
    k.external.current = some tid ∧ (k.external.task? tid).any (·.phase.isUser) = true ∧
    k.RIP = b.rip ∧ k.regValue .rsp = b.rsp ∧
    (k.regValue .rax).setWidth 32 = (r.regValue .rax).setWidth 32 := by
  obtain ⟨ref, _⟩ := h.user
  have found := TaskAt.lookup ref.toTaskAt
  refine ⟨h.selected, ?_, h.pc, h.sp, ?_⟩
  · rw [found]
    exact ref.user
  · have regs : r.GPR = k.GPR := h.regs
    exact congrArg (fun g => (g[X86.Syntax.Reg.rax.fin.val]).setWidth 32) regs.symm

/-- A RAM contract's known bytes in the call's output (including the P-256 length header)
are observable at exactly the requested address and length in the returning task. -/
theorem Done.memory {tid b watch r k} (h : Done tid b watch r k) (base : Nat) (bs : ByteArray)
    (bound : base + bs.size ≤ AddressSpace.userAddressLimit)
    (watched : ∀ i < bs.size, watch (BitVec.ofNat 64 (base + i)))
    (holds : HoldsBytes r.external base bs.data.toList) :
    Spec.Gate.memory k tid base bs.size = some bs := by
  obtain ⟨ref, _⟩ := h.user
  have found : k.external.task? tid = some ref.task := TaskAt.lookup ref.toTaskAt
  have mapped : k.external.space? ref.task.space = some ref.space := Option.get_mem ref.spacePresent
  have current : Memory.space k.external = ref.space := by
    simp [Memory.space, KernelData.currentSpace?, KernelData.currentTask?, ref.selected, found, mapped]
  apply memory_of_ram found mapped _ base bs bound watched holds
  rw [← current]
  exact h.bytes

end ProvableZdr.Gate.CryptoBridge
