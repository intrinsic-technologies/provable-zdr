import ProvableZdr.Gate.Contracts.Receive.AttestDrawArguments
import ProvableZdr.Gate.Contracts.CallSetup.WrapperIssueRoutes
import ProvableZdr.Gate.Contracts.CallSetup.LastProtected
import ProvableZdr.Gate.Contracts.CallSetup.RegisterHistory

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser CryptoBridge CallSetup X86 X86Proofs

private def drawCallPath : InstructionPath :=
  ⟨fun j => ([0x401450,0x401453] : List (BitVec 64)).getD j 0,1⟩

/-- Recover the dispatcher MOV at the particular getrandom CALL, including
any idle decisions between the MOV and the CALL. -/
theorem attest_draw_call_argument {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x401453) (coverage : GateTransferCoverage) : s.regValue .rdi = s.regValue .rbp := by
  have incoming : NoExceptionalIncoming drawCallPath := NoExceptionalIncoming.of_transfers
    (by unfold ProtectedInterior; decide +kernel) (by decide +kernel) coverage
  obtain ⟨_,e,_,_,_,_,src,_,live,ip,ran,_,carry⟩ :=
    incoming.last_step inv ⟨0,by decide⟩ ⟨_,Control.activeContext sel.1 sel.2,pc⟩ (by decide) (by decide)
  obtain ⟨kernel,di,bp⟩ := attest_draw_argument_move src.endpoint.refined.machine live ip ran
  have view := carry (by unfold KernelTables; rw [kernel])
  calc s.regValue .rdi = e.after.regValue .rdi := by rw [view.cpu]; rfl
       _ = e.after.regValue .rbp := di.trans bp.symm
       _ = s.regValue .rbp := by rw [view.cpu]; rfl

/-- The two registers still agree at the original SYSCALL of this invocation.
The reverse CALL census pins the caller, and the six wrapper rows frame both
registers along the recorded prefix. -/
theorem attest_draw_issue_argument {h issue w} (inv : Invariant installed h issue.before w)
    (origin : WrapperIssuePrefix getrandomPrelude h issue) (coverage : GateTransferCoverage) :
    issue.before.regValue .rdi = issue.before.regValue .rbp := by
  cases origin with
  | @push pre s i u body c j split src sel call direct encoded trace _ _ _ _ _ _ =>
    subst h
    obtain ⟨row,_,atRow,_⟩ := gateCallSite_of_length direct
    have listed := relative_source_listed (atRow ▸ row.control.1) (atRow ▸ row.control.2.1)
      (by decide) (by decide) encoded
    have pc : s.RIP = 0x401453 := BitVec.toNat_inj.mp (List.mem_singleton.mp (wrapper_issue_callers.2.1 ▸ listed))
    have eq := attest_draw_call_argument src sel pc coverage
    have m := src.endpoint.refined.machine
    have di : u.regValue .rdi = s.regValue .rdi := row.register m sel atRow call.step 7 (by decide)
    have bp : u.regValue .rbp = s.regValue .rbp := row.register m sel atRow call.step 5 (by decide)
    obtain ⟨_,_,tables,_⟩ := row.push m sel atRow call.step
    have solo := (dispatcher_solo src.endpoint sel (by rw [pc]; decide)).of_tables tables
    let push : Edge := ⟨s,.run i,u,[]⟩
    have path := (last_segment (e := push) inv.reached).2
    have machines (e : Edge) (mem : e ∈ body) : ∃ past, Control.MachineControl past e.before := by
      obtain ⟨n,atIndex⟩ := List.getElem?_of_mem (List.mem_append_right pre (List.mem_cons_of_mem push mem))
      obtain ⟨_,prior⟩ := inv.prefix n e atIndex
      exact ⟨_,prior.endpoint.refined.machine⟩
    have allowed : ∀ ip ∈ body.filterMap parentInstruction, ip ∈ getrandomPrelude.sites := by
      rw [trace]
      exact fun _ mem => mem
    have equalDI := solo_register_history .rdi (· ∈ getrandomPrelude.sites)
      (fun m live ip run => by
        obtain ⟨kern,kept,_⟩ := attest_draw_wrapper_registers m live ip run
        exact ⟨by unfold KernelTables; rw [kern],kept⟩) path solo machines allowed
    have equalBP := solo_register_history .rbp (· ∈ getrandomPrelude.sites)
      (fun m live ip run => by
        obtain ⟨kern,_,kept⟩ := attest_draw_wrapper_registers m live ip run
        exact ⟨by unfold KernelTables; rw [kern],kept⟩) path solo machines allowed
    exact equalDI.trans (di.trans (eq.trans (bp.symm.trans equalBP.symm)))

end ProvableZdr.Gate.Proof.Receive
