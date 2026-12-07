import ProvableZdr.Gate.Contracts.CallSetup.IncomingTransfers
import ProvableZdr.Gate.Contracts.CallSetup.SyscallSave
import ProvableZdr.Gate.Contracts.CallSetup.SyscallResume

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess X86Proofs.VM

/-- The 26 measured SYSCALL instructions in release text. Each uses the
two-byte x86 encoding. -/
def syscallPCs : List (BitVec 64) := [
  0x4000ae,0x4000ce,0x4000f6,0x400115,0x400136,0x400155,0x40016e,0x400190,0x4001b4,
  0x4001da,0x4001f3,0x400214,0x400232,0x400255,0x400270,0x400295,0x4002ae,0x4002ce,
  0x400306,0x400328,0x400349,0x400367,0x400386,0x4003a6,0x4003c6,0x4003e6]

private noncomputable def syscallChecked (p : BitVec 64) : Bool :=
  let off := p.toNat-0x400000
  decide (chunkedRead Img.textSection.bytes off 2 = [0x0f,0x05] ∧ off+2 ≤ Img.textSection.bytes.size ∧
    Img.textSection.address + BitVec.ofNat 64 off = p ∧ 0x400000 ≤ p.toNat ∧ p.toNat < 0x407000 ∧
    p.toNat ∉ ReleasePC.repeatString ∧ savedContinuation (BitVec.add p 2).toNat = true)

private theorem checked : syscallPCs.all syscallChecked = true := by decide +kernel

/-- The real pending entry created at each measured SYSCALL records a
release continuation and preserves RSP and every saved return slot. -/
theorem syscall_issues_context {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (site : s.RIP ∈ syscallPCs)
    (run : Engine.step P s (.run i) = .next u es) :
    ∃ task entry, u.external.current = some pid1 ∧ u.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
      entry.context.get .rsp = stackPtr s ∧ entry.context.get .rax = s.regValue .rax ∧
      entry.returnPoint.rip = BitVec.add s.RIP 2 ∧
      savedContinuation entry.returnPoint.rip.toNat = true ∧ ∀ f, SlotSaved s f → SlotSaved u f := by
  obtain ⟨bytes,bounds,place,lo,hi,single,saved⟩ := of_decide_eq_true
    (show decide _ = true from List.all_eq_true.mp checked s.RIP site)
  obtain ⟨t,entry,selected,found,phase,rsp,rax,ret,keep⟩ := syscall_saves_stack_rax m active ⟨lo,hi⟩ single
    (Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections])
      _ 2 bytes (by decide) bounds place) run
  exact ⟨t,entry,selected,found,phase,rsp,rax,ret,ret ▸ saved,keep⟩

end ProvableZdr.Gate.Proof.CallSetup
