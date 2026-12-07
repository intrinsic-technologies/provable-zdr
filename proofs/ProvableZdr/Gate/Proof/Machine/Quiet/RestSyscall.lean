import ProvableZdr.Gate.Proof.Pid1Prov.IssueSource
import ProvableZdr.Gate.Contracts.Wire.WireEntry
import ProvableZdr.Gate.Contracts.Launch.SyscallEntry

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs X86.UserProcess

/-- Issuing any measured syscall preserves refinement. The saved registers in the
successor identify the read, write and kill wrappers. The terminal cut supplies
the guard when the issued syscall is pause. -/
theorem refined_syscall {h s w i u es} (inv : Invariant installed h s w) (target : MachineInv u)
    (active : Control.selected s) (site : s.RIP ∈ CallSetup.syscallPCs) (hist : h ≠ [])
    (step : Engine.step P s (.run i) = .next u es) (cut : CutArrival h s (.run i) u es w) :
    Refinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  obtain ⟨task,found,rfl,rfl⟩ := Pid1Prov.measuredSyscall_pending inv active site step
  let u := Syscall.pending s pid1 task i.bits
  let entry := Syscall.entryOf (attemptState s i.bits)
  let newer := {task with phase := Task.Phase.syscall entry}
  have frame : u.external = s.external.setTask pid1 newer := rfl
  have got : u.external.task? pid1 = some newer := by rw [frame]; simp [task?_setTask]
  obtain ⟨pc,_,ret,row,saved⟩ := Coverage.pid1SiteNumbers_of_ctx target.pid1Ctx
    newer entry got rfl _ rfl
  have atPC : s.RIP = pc := by
    change (Syscall.entryOf (attemptState s i.bits)).returnPoint.rip = _ at ret
    rw [Syscall.entryOf_returnPoint] at ret
    change BitVec.add s.RIP 2 = BitVec.add pc 2 at ret
    have eq := congrArg (fun x : BitVec 64 => x - 2) ret
    exact (BitVec.add_sub_cancel s.RIP 2).symm.trans (eq.trans (BitVec.add_sub_cancel pc 2))
  rw [← atPC] at row
  have rax : s.regValue .rax = Engine.syscallNumber entry.context := by
    change (Machine.ThreadContext.capture (Syscall.afterSyscall (attemptState s i.bits))).get .rax = _ at saved
    rw [Syscall.afterSyscall_rax] at saved
    exact saved
  have reuse (other : ∃ v, Engine.step P s (.run i) = .next v [] ∧
      Reached installed (h ++ [⟨s,.run i,v,[]⟩]) v ∧ Refinement installed (h ++ [⟨s,.run i,v,[]⟩]) v w) :
      Refinement installed (h ++ [⟨s,.run i,u,[]⟩]) u w := by
    obtain ⟨v,ran,_,refined⟩ := other
    have eq : v = u := (Step.Result.next.inj (ran.symm.trans step)).1
    rw [← eq]
    exact refined
  have key : ∀ r ∈ Coverage.syscallRows, (r.2 = 0 → r.1 = 0x4000ce) ∧
      (r.2 = 1 → r.1 = 0x40016e) ∧ (r.2 = 62 → r.1 = 0x400295) := by decide +kernel
  obtain ⟨rd,wr,kill⟩ := key _ row
  by_cases r : (Engine.syscallNumber entry.context).toNat = 0
  · exact reuse (Contracts.Wire.wire_entry_refinement inv hist active (.inl
      ⟨BitVec.eq_of_toNat_eq (rd r),rax.trans (BitVec.eq_of_toNat_eq r)⟩) i)
  by_cases wri : (Engine.syscallNumber entry.context).toNat = 1
  · exact reuse (Contracts.Wire.wire_entry_refinement inv hist active (.inr
      ⟨BitVec.eq_of_toNat_eq (wr wri),rax.trans (BitVec.eq_of_toNat_eq wri)⟩) i)
  by_cases k : (Engine.syscallNumber entry.context).toNat = 62
  · exact reuse (kill_syscall_refinement inv hist active (BitVec.eq_of_toNat_eq (kill k))
      (rax.trans (BitVec.eq_of_toNat_eq k)) i)
  apply (Successor.syscall_entry_guarded (u := u) (entry := entry) inv hist active found step frame
    (fun nr => (cut inv.endpoint.memory).terminalPause (.inr ⟨newer,entry,got,rfl,nr⟩)) k ?_ ?_).2
  · intro _ _ _ _ _ _ nr saved _
    exact (r (saved.symm.trans nr)).elim
  · intro _ _ _ _ _ _ nr saved _
    exact (wri (saved.symm.trans nr)).elim

end ProvableZdr.Gate.Proof.QuietRest
