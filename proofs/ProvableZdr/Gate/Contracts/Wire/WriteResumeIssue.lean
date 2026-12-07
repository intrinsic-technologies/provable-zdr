import ProvableZdr.Gate.Contracts.Wire.WriteIssueInterval
import ProvableZdr.Gate.Proof.Machine.Defs

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser Proof.CallSetup Contracts.Reply

/-- Specialize the saved-entry issue theorem to a blocked scalar write. The
present machine invariant identifies its RET, and the uninterrupted saved
entry interval places the issuing SYSCALL after the recorded frame CALL. -/
theorem resumed_write_issue {h s w answers u es c pre issued old ch f next b j}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (p : PendingSend installed h ⟨s,.resume pid1 answers,u,es⟩ c w pre issued old ch f next b j)
    (call : (Edge.mk s (.resume pid1 answers) u es).call = some c) (nr : c.nr = 1)
    (recorded : ∀ {entry sysPre issue delay}, EntryInterval h entry sysPre issue delay →
      ∃ pc, parentInstruction issue = some pc ∧ entry.returnPoint.rip = pc + 2) :
    ∃ z ∈ h.drop (pre.length+1), wireSyscallEntry issued z = true := by
  obtain ⟨task,entry,it,found,blocked,_⟩ := p.iterator
  have saved : SavedEntry s entry := ⟨task,found,.inr ⟨_,blocked⟩⟩
  obtain ⟨sysPre,issue,delay,span⟩ := entry_interval inv.reached saved
  obtain ⟨pc,record,returns⟩ := recorded span
  have number : (Engine.syscallNumber entry.context).toNat = 1 := by
    simp [Edge.call,found,blocked] at call
    exact (congrArg Call.nr call).trans nr
  have ret := measured_write_return mi.pid1Ctx saved number
  have same : pc = (0x40016e : BitVec 64) := by
    have eq := congrArg (fun x : BitVec 64 => x - 2) (returns.symm.trans ret)
    simpa [BitVec.add_sub_cancel] using eq
  apply write_issue_since_call inv p.origin p.pc span
  rw [record,same]
  rfl

end ProvableZdr.Gate.Contracts.Wire
