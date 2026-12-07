import ProvableZdr.Gate.Proof.Sub.ChildExecPath.Source
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.Saved
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.Registers

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 Extra Extra.ChildTrack

/-- The same register condition describes a running child, a parked CPU
context, and the kernel copy of the final SYSCALL entry. -/
def ResumeRegs (s : KernelState) (tid : Tid) : Prop :=
  ∀ r, taskResume? s tid = some r →
    (r.pc ∈ configUses → r.ctx.get .rax = 0x44e008) ∧
    (r.pc ∈ pathUses ∨ (r.pending = true ∧ r.pc = 0x400257) → r.ctx.get .rdi = 0x407105)

theorem ResumeRegs.saved {s u tid} (held : ResumeRegs s tid)
    (same : taskResume? u tid = taskResume? s tid) : ResumeRegs u tid :=
  fun r hit => held r (same ▸ hit)

theorem ResumeRegs.born {pre f tid p} (birth : Birth pre f tid p) (atFork : PendingForkAt f.before) :
    ResumeRegs f.after tid := by
  obtain ⟨call,_,nr,t,found,parked⟩ := birth.2.2.2.1
  obtain ⟨_,before,phase⟩ := pendingSyscall_lookup call
  have pc := (atFork _ _ before phase nr).2.1
  intro r shown
  simp only [taskResume?,found,Option.bind_eq_bind,Option.bind_some,parked] at shown
  cases Option.some.inj shown
  change (call.entry.returnPoint.rip.toNat ∈ configUses → _) ∧
    (call.entry.returnPoint.rip.toNat ∈ pathUses ∨ (false = true ∧ _) → _)
  rw [pc]
  constructor
  · intro use; exact absurd use (by decide +kernel)
  · rintro (use | ⟨bad,_⟩)
    · exact absurd use (by decide +kernel)
    · cases bad

theorem ResumeRegs.live {s tid} (held : ResumeRegs s tid) (owner : KernelData.UserExecution s.external tid) : LiveRegs s :=
  let row := held _ (resume_live owner)
  ⟨row.1,fun pc => row.2 (.inl pc)⟩

theorem ResumeRegs.of_live {s tid} (held : LiveRegs s) (owner : KernelData.UserExecution s.external tid) : ResumeRegs s tid := by
  intro r hr
  cases Option.some.inj ((resume_live owner).symm.trans hr)
  refine ⟨held.1,?_⟩
  rintro (pc | ⟨bad,_⟩)
  · exact held.2 pc
  · cases bad

/-- The return-point census identifies the final pending wrapper without
assuming an exec reply or a successful path allocation. -/
theorem pending_return {s tid} (mi : MachineInv s) (other : tid ≠ pid1) (call : KernelData.PendingSyscall s.external tid)
    (nr : Engine.syscallNumber call.entry.context = 59) : call.entry.returnPoint.rip.toNat = 0x400257 := by
  have gate : childExecutable s tid ≠ some 4 := by
    intro engine
    have allowed := (mi.childCalls.engine.pending tid other call engine).1.allowed
    rw [nr] at allowed
    exact absurd allowed (by decide)
  obtain ⟨pc,ret,listed⟩ := (mi.childCalls.gate.pending tid other call gate).row
  rw [nr] at listed
  have ip : pc.toNat = 0x400255 := by
    have all : ∀ a ∈ Coverage.syscallRows, a.2 = 59 → a.1 = 0x400255 := by decide +kernel
    exact all _ listed rfl
  rw [ret,BitVec.toNat_inj.mp (show pc.toNat = (0x400255 : BitVec 64).toNat from ip)]
  rfl

theorem saved_of_rows {s tid} (mi : MachineInv s) (other : tid ≠ pid1)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 59)
    (regs : ResumeRegs s tid) (bytes : ChildBytes s tid) : SavedPath s tid := by
  let r : Extra.Resume := ⟨true,call.entry.returnPoint.rip.toNat,call.entry.context⟩
  have shown : taskResume? s tid = some r := (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  have pointer := (regs r shown).2 (.inr ⟨rfl,pending_return mi other call nr⟩)
  exact ⟨bytes.2.2,call,congrArg BitVec.toNat pointer⟩

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
