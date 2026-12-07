import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ScalarReadBody
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ReadvBody
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.MiscReadTop

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoExit
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open IoFrames Quiet.Handlers Sub.CatalogFrames

private theorem selected_current {sid : Option SocketId} {k u : KernelData}
    (frame : SelectedFrame sid k u) : u.current = k.current := by
  cases sid <;> exact frame.rows.current

private theorem read_selected {s : KernelState} {tid answers cpu r}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid) (raw : RawArguments)
    (ran : Syscalls.execute s.external 0 raw answers cpu = .ok r) : r.kernel.current = some tid := by
  obtain ⟨last,body,result⟩ := execute_handler
    (handler := fun a => growingStacks (Files.Read.execute (.decode a))) rfl
    (fun ok => (sn_growing (sn_read _) ok).2 mi.pid1.noKvm) ran
  rw [result]
  apply KernelFrame.stack_retries (Q := fun _ k => k.current = some tid) _ body
  intro c next out growth ok
  have targets := growth.induct_state (A := ScalarTargets _ _) (scalarTargets_of_call mi call raw)
    (fun _ id start count reg _ t => t.grow id start count reg.permissions reg.kind)
  have vs := growth.induct_state (A := OnlyVsockSockets) mi.sockets (by
    intro v id start count reg _ held
    unfold StackGrowth.grow
    split <;> exact held)
  exact (selected_current (read_body_selected _ vs targets ok)).trans
    (growth.quiet.current.trans call.selected)

private theorem readv_selected {s : KernelState} {tid answers cpu r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (nr : (Engine.syscallNumber call.entry.context).toNat = 19)
    (ran : Syscalls.execute s.external 19 (Engine.syscallArguments call.entry.context) answers cpu = .ok r) :
    r.kernel.current = some tid := by
  obtain ⟨child,engine⟩ := engine_of_readv mi call nr
  have fd := engine_read_fd mi child engine call (.inr nr)
  obtain ⟨last,body,result⟩ := execute_handler
    (handler := fun a => growingStacks (Files.Readv.execute (.decode a))) rfl
    (fun ok => (sn_growing (sn_readv _) ok).2 mi.pid1.noKvm) ran
  rw [result]
  apply KernelFrame.stack_retries (Q := fun _ k => k.current = some tid) _ body
  intro c next out growth ok
  have targets := growth.induct_state (A := ReadFd _) fd (fun _ id start count reg _ t => t.grow id start count reg.permissions reg.kind)
  exact (readv_body _ targets ok).rows.current.trans (growth.quiet.current.trans call.selected)

/-- Among these five I/O handlers, only write and writev can complete with a fatal exit. -/
theorem writes {s u : KernelState} {tid answers es r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (listed : (Engine.syscallNumber call.entry.context).toNat ∈ ([0, 1, 2, 19, 20] : List Nat))
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (noReturn : ∀ v, r.outcome ≠ .returns v) (noBlock : r.outcome ≠ .blocked)
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    r.outcome = .exits ∧ (Engine.syscallNumber call.entry.context = 1 ∨ Engine.syscallNumber call.entry.context = 20) := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have fd := KernelFrame.callerTargets mi call
  have exits (allowed : ProvableZdr.Gate.Proof.Walk.NoRestore r.outcome) : r.outcome = .exits := by
    cases out : r.outcome with
    | returns v => exact (noReturn v out).elim
    | blocked => exact (noBlock out).elim
    | exits => rfl
    | executes ip sp => exact (allowed.2 _ _ out).elim
    | restores i fp => exact (allowed.1 _ _ out).elim
  have impossible (selected : r.kernel.current = some tid) (out : r.outcome = .exits) : False := by
    obtain ⟨eq,_,idle⟩ := completeSyscall_exits out done_
    rw [eq,selected] at idle
    contradiction
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with n | n | n | n | n
  · have nr : Engine.syscallNumber call.entry.context = 0 := BitVec.eq_of_toNat_eq n
    rw [nr] at ran
    exact (impossible (read_selected mi call _ ran) (exits (Handlers.read ready mi.sockets fd ran).2)).elim
  · have nr : Engine.syscallNumber call.entry.context = 1 := BitVec.eq_of_toNat_eq n
    rw [nr] at ran
    exact ⟨exits (Handlers.write ready mi.sockets fd ran).2,.inl nr⟩
  · have nr : Engine.syscallNumber call.entry.context = 2 := BitVec.eq_of_toNat_eq n
    rw [nr] at ran
    obtain ⟨v,_,_,_,_,out,_,_⟩ := Files.dispatch_return
      (body := fun a => growingStacks (Files.Open.execute (.decode a))) rfl ran
    exact (noReturn v out).elim
  · have nr : Engine.syscallNumber call.entry.context = 19 := BitVec.eq_of_toNat_eq n
    rw [nr] at ran
    exact (impossible (readv_selected mi call n ran) (exits (Handlers.readv ready mi.sockets fd ran).2)).elim
  · have nr : Engine.syscallNumber call.entry.context = 20 := BitVec.eq_of_toNat_eq n
    rw [nr] at ran
    exact ⟨exits (Handlers.writev ready mi.sockets fd ran).2,.inr nr⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoExit
