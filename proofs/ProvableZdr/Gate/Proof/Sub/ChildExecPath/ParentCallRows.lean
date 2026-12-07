import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentBodyRows
import ProvableZdr.Gate.Proof.Machine.Extra.ChildForkEmpty

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame Procs Extra Extra.ChildTrack
open KfFields

/-- The native PID-1 handlers keep the saved registers of a surviving child.
The lifetime rules exclude another allocating fork while this child is outstanding. -/
theorem stored_parent_call {base h s w tid answers r} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (live : outstandingChild h = some tid) (other : tid ≠ pid1) (old : StoredRows base tid s.external)
    (call : KernelData.PendingSyscall s.external pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : StoredRows base tid r.kernel := by
  let F := ParentTaskRows base tid
  let raw := Engine.syscallArguments call.entry.context
  have mi := src.machine
  have init : F s.external := ⟨old,fun eq => other (Option.some.inj (eq.symm.trans call.selected))⟩
  have start : RetryWalk.State F s.external :=
    ⟨init,Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions,mi.pid1.noKvm,mi.sockets⟩
  obtain ⟨cur,found,phase⟩ := pendingSyscall_lookup call
  obtain ⟨_,_,regs⟩ := mi.pid1Ctx.pending found phase
  have allowed := regs.1.allowed
  simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
  rcases allowed with n|n|n|n|n|n|n|n|n|n|n|n|n|n|n|n
  · exact (FileIO.dispatch mi init call (by rw [n]; decide) ran).rows
  · exact (FileIO.dispatch mi init call (by rw [n]; decide) ran).rows
  · exact old.tables (Files.open_dispatch_task_contexts ((BitVec.eq_of_toNat_eq (y := 2#64) n) ▸ ran)).1
  · exact old.tables (Files.close_dispatch_tables mi.sockets ((BitVec.eq_of_toNat_eq (y := 3#64) n) ▸ ran)).2.1
  · rw [BitVec.eq_of_toNat_eq (y := 9#64) n] at ran
    exact ParentTaskRows.returning init (f := fun a => Memory.Mmap.execute (.decode a)) rfl
      (MmapCall.body_preserves (S := F) ParentTaskRows.memory
        (fun h file => h.tables (Handlers.syncFile _ file).tasks (Handlers.syncFile _ file).current) _) ran
  · have nr := BitVec.eq_of_toNat_eq (y := 16#64) n
    apply ParentTaskRows.dispatch (op := fun raw => growingStacks (Ioctl.execute (.decode raw))) rfl _ (nr ▸ ran)
    intro last out body
    exact (ioctl_body_preserves (S := F) _ (fun _ _ _ _ _ _ h => h.grow ..)
      ParentTaskRows.memory (fun _ h => h.tables) init (KernelFrame.ioctlSite mi call nr) body).1.rows
  · rw [(pause_kernel call ((BitVec.eq_of_toNat_eq (y := 34#64) n) ▸ ran)).1]
    exact (init.selected cur _).rows
  · rw [BitVec.eq_of_toNat_eq (y := 41#64) n] at ran
    exact ParentTaskRows.returning init (f := fun a => Socket.Create.execute (.decode a)) rfl
      (Installs.socket_preserves_at F (fun _ _ _ h _ => h.tables) (fun _ _ _ _ _ _ _ h _ => h.tables) _) ran
  · rw [BitVec.eq_of_toNat_eq (y := 42#64) n] at ran
    exact ParentTaskRows.dispatch (op := fun a => growingStacks (Socket.Connect.execute (.decode a))) rfl
      (fun body => (ParentTaskRows.growing_state (ParentTaskRows.connect _) start rfl body).rows) ran
  · cases live.symm.trans (empty_at_pending_fork inv mi src.extra.transfers src.prefixMachine call (BitVec.eq_of_toNat_eq n))
  · rw [BitVec.eq_of_toNat_eq (y := 61#64) n] at ran
    exact ParentTaskRows.dispatch (op := fun a => growingStacks (Wait4.execute a)) rfl
      (fun body => (ParentTaskRows.growing_state (ParentTaskRows.wait _) start rfl body).rows) ran
  · have nr := BitVec.eq_of_toNat_eq (y := 62#64) n
    apply ParentTaskRows.dispatch (op := Kill.execute) rfl _ (nr ▸ ran)
    intro last out body
    obtain ⟨_,_,effect⟩ := KillCall.handlerEffect inv call nr body
    exact (init.kill effect).rows
  · rw [BitVec.eq_of_toNat_eq (y := 228#64) n] at ran
    exact ParentTaskRows.returning init (f := fun a => growingStacks (Time.ClockGettime.execute (.decode a))) rfl
      (ParentTaskRows.growing (clock_body_preserves _ ParentTaskRows.memory (fun _ _ h _ _ => h.tables)
        (fun _ => ParentTaskRows.changing _))) ran
  · rw [BitVec.eq_of_toNat_eq (y := 230#64) n] at ran
    exact ParentTaskRows.dispatch (op := fun a => growingStacks (Time.Nanosleep.execute (.decode a))) rfl
      (fun body => (ParentTaskRows.growing (Files.NanosleepReturn.body_preserves _ ParentTaskRows.block
        (ParentTaskRows.changing _) (fun h _ => h.tables)) init body).rows) ran
  · rw [BitVec.eq_of_toNat_eq (y := 293#64) n] at ran
    exact ParentTaskRows.returning init (f := fun a => growingStacks (Pipe.create a.arg1 (a.arg2.setWidth 32))) rfl
      (ParentTaskRows.growing (pipe_body_preserves (S := F) (owns := fun _ => True) _ _ (fun _ _ => trivial)
        (fun _ _ _ {_ _ _} h body => h.memory (MemoryFrame.write body))
        (fun _ _ _ _ _ _ _ _ _ h body => by cases body; exact h.tables)
        (fun _ _ _ _ h body => by cases body; exact h.tables))) ran
  · rw [BitVec.eq_of_toNat_eq (y := 318#64) n] at ran
    exact ParentTaskRows.returning init (f := fun a => growingStacks (Getrandom.execute (.decode a))) rfl
      (ParentTaskRows.growing (random_body_preserves ParentTaskRows.memory (fun h => h.tables) _)) ran

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
