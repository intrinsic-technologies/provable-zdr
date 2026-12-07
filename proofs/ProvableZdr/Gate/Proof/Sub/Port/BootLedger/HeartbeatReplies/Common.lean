import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.Quiet

/-! # Boot ledger: shared facts of the heartbeat call walks

* `saved_site`: the measured `SYSCALL` row of the carried entry and the RET PC of its completion.
* `close_not_blocked`: a carried `close` (chain `[0x4005cb, 0x400ab7, 0x40000a]`) is never blocked:
  PID 1's blocked waits carry the number of the call that installed them (`ParentWaitArgs`), and
  a VSOCK send wait carries a write. -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup

namespace K2d

/-- The measured `SYSCALL` row of the carried entry, and the RET PC of its completion. -/
theorem saved_site {s : KernelState} (mi : MachineInv s) {task entry}
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry) :
    ((Pid1Prov.savedIssueContext entry).RIP.toNat, (Engine.syscallNumber entry.context).toNat) ∈
        Coverage.syscallRows ∧
      Engine.syscallArguments entry.context =
        Engine.syscallArguments (Pid1Prov.savedIssueContext entry) ∧
      (Pid1Prov.savedIssueContext entry).get .rax = Engine.syscallNumber entry.context ∧
      ∀ v, (entry.complete v).RIP.toNat = (Pid1Prov.savedIssueContext entry).RIP.toNat + 2 := by
  obtain ⟨pc, rip, regs, rax, _⟩ := Sub.Pid1Stack.measured_of_carries mi found carries
  have savedRip : (Pid1Prov.savedIssueContext entry).RIP = pc := by
    change entry.returnPoint.rip - (2 : BitVec 64) = pc
    rw [rip]
    exact BitVec.add_sub_cancel _ _
  have row := regs.row
  have small : pc.toNat + 2 < 18446744073709551616 := by
    simp only [Coverage.syscallRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false] at row
    omega
  refine ⟨savedRip ▸ row, rfl, rax, fun v => ?_⟩
  rw [Census.syscallComplete_rip, rip, savedRip]
  change (pc + 2).toNat = _
  rw [BitVec.toNat_add]
  have two : (2 : BitVec 64).toNat = 2 := rfl
  rw [two]
  omega

/-- A carried `close` from `boot::heartbeat` is never blocked. -/
theorem close_not_blocked {h s w d u es task entry wait} (k : Carried h s w d u es task entry)
    (chain : callers h = [0x4005cb, 0x400ab7, 0x40000a]) (ph : task.phase = .blocked entry wait) :
    False := by
  have c : callers h ∈ socketChains := by simp [chain, socketChains]
  have row := (saved_rows k.st c k.found).2 wait ph
  rw [chain] at row
  obtain ⟨lo, hi, -, -⟩ := row
  obtain ⟨site, -, -, -⟩ := saved_site k.parts.machine k.found k.carries
  have nr : (Engine.syscallNumber entry.context).toNat = 3 := by
    simp only [Coverage.syscallRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false] at site
    omega
  have args := k.parts.stop.pid1WaitArgs k.found ph
  have nr' : Engine.syscallNumber entry.context = 3 := BitVec.eq_of_toNat_eq nr
  cases wait with
  | socket sw =>
    cases sw with
    | vsock vw =>
      cases vw with
      | send it =>
        have one := k.parts.machine.pid1Ctx.blocked_send_number k.found ph
        omega
      | _ => simp_all [Extra.KernelStop.ParentWaitArgs]
  | _ => simp_all [Extra.KernelStop.ParentWaitArgs]

end K2d
end ProvableZdr.Gate.Proof.Boot
