import ProvableZdr.Gate.Proof.Sub.PreExec.ParentKernel
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentRetryRows

namespace ProvableZdr.Gate.Proof.Sub.PreExec
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Extra Extra.ChildTrack KernelFrame ChildExecPath

namespace PeerRegisters
abbrev Rows := SwitchContext.StoredRows

theorem of_phases {s tid k u} (rows : Rows s tid k) (phase : PhaseFrame k u) : Rows s tid u :=
  (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.SwitchContexts ProvableZdr.Gate.Proof.Sub.ChildExecPath.SwitchContext.phase_stored)
    phase rows

theorem tables {s tid k u} (rows : Rows s tid k) (same : u.tasks = k.tasks) : Rows s tid u :=
  of_phases rows (PhaseFrame.tables same)

private theorem reap {s tid k} (rows : Rows s tid k) (pid : ProcessId) : Rows s tid (k.reapProcess pid) := by
  intro t hit
  simp only [KernelData.reapProcess,KernelData.task?,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map] at hit
  obtain ⟨before,was,rfl⟩ := Option.map_eq_some_iff.mp hit
  have prior := rows before (by simpa only [KernelData.task?,Std.TreeMap.get?_eq_getElem?] using was)
  split <;> first | exact prior | skip
  rename_i entry target addr usage blocked
  rw [blocked] at prior
  split <;> first | exact prior | simpa only [blocked] using prior

/-- Inside PID 1's retry or syscall body, mutable caller state belongs to a distinct task. -/
structure Away (s : KernelState) (tid : Tid) (k : KernelData) : Prop where
  rows : Rows s tid k
  off : k.current ≠ some tid

theorem Away.tables {s tid k u} (h : Away s tid k) (tasks : u.tasks = k.tasks := by rfl)
    (sel : u.current = k.current := by rfl) : Away s tid u :=
  ⟨PeerRegisters.tables h.rows tasks, sel ▸ h.off⟩

theorem Away.selected {s tid k id} (h : Away s tid k) (cur : k.current = some id) (t : Task) :
    Away s tid (k.setTask id t) := ⟨h.rows.set t (fun eq => (h.off (eq ▸ cur)).elim),h.off⟩

instance (s : KernelState) (tid : Tid) : KfFields.RetryWalk.BodyProperty (Away s tid) where
  tables h tasks _ _ _ _ _ _ sel := h.tables tasks sel
  task h _ _ _ _ cur := h.selected cur _
  stores h edits := by cases Procs.MemoryFrame.of_stores edits; exact h.tables
  queue id info h := ⟨of_phases h.rows (PhaseFrame.modify _ id _ (fun _ _ => rfl)),h.off⟩
  fatal pid proc status members h := ⟨of_phases h.rows (PhaseFrame.groupExit _ pid proc status members),nofun⟩
  reap pid _ _ h := ⟨reap h.rows pid,h.off⟩
  grow _ h := by unfold StackGrowth.grow; split <;> exact h.tables

private theorem traced {s tid k u t e w} (rows : Rows s tid k) (other : tid ≠ pid1)
    (ready : Files.DeliveryReady k) (free : VM.NoKvm k) (sockets : OnlyVsockSockets k)
    (hit : k.task? pid1 = some t) (gate : GateWait w) (trace : Resume.RetryTrace k u pid1 t e w) :
    Rows s tid u := by
  cases trace with
  | @intro op c mid out committed es pick active body record release =>
    have initial : Away s tid {k with current := some pid1} := ⟨rows,fun eq => other (Option.some.inj eq).symm⟩
    have state : KfFields.RetryWalk.State (Away s tid) c.kernel := active ▸
      ⟨initial.selected rfl _,
        (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.started_ready) (entry := e) hit ready,
        ⟨free.files,free.vms⟩,sockets⟩
    have kept := KfFields.RetryWalk.chosen gate pick state body
    have last : Away s tid committed := by
      cases record with
      | returns i t val sel row => exact kept.1.selected sel _
      | blocked | exits => exact kept.1
    let final := {committed with current := Resume.restoredSelection k committed out}
    exact tables (show Rows s tid final from last.rows) (KernelStop.tasks_after_release release)

theorem parent_retry : ParentResumeStored := by
  intro h s u answers es tid src other rows step
  obtain ⟨r,ran,rfl⟩ := Resume.resume_cases step
  obtain ⟨_,last,body,finish⟩ := Resume.run_value ran
  change Rows s tid r.kernel
  rw [finish]
  obtain ⟨_,facts⟩ := src.machine.procs
  unfold Syscalls.resume at body
  apply stack_retries (Q := fun _ k => Rows s tid k) _ body
  intro c last value growth action
  have prior := growth.induct_state (A := fun k => Files.DeliveryReady k ∧ VM.NoKvm k ∧ OnlyVsockSockets k)
    ⟨Files.DeliveryReady.of_process src.machine.pid1.pid1Process src.machine.defaultActions,src.machine.pid1.noKvm,src.machine.sockets⟩ (by
      intro k id start count region upper h
      unfold StackGrowth.grow; split <;> exact ⟨⟨h.1.root,h.1.init,h.1.actions⟩,⟨h.2.1.files,h.2.1.vms⟩,h.2.2⟩)
  have waits := (facts.waits.of_tasks growth.quiet.tasks) pid1
  have init := tables rows growth.quiet.tasks
  unfold withDriverReleaseOnCompletion at action
  have tail := Transfers.run_get_bind action
  split at tail
  rotate_left
  · cases tail
  obtain ⟨v,mid,body,tail⟩ := run_bind_ok tail
  obtain ⟨t,e,w,found,blocked,_,_,path⟩ := Resume.resumeStep_trace prior.1 prior.2.2 waits body
  have kept := traced init other prior.1 prior.2.1 prior.2.2 found (waits _ _ _ found blocked) path
  have tail := Transfers.run_get_bind tail
  split at tail
  · obtain ⟨_,next,sweep,done_⟩ := run_bind_ok tail
    cases done_
    exact tables kept (Files.driver_tasks sweep)
  · cases tail; exact kept

end PeerRegisters
end ProvableZdr.Gate.Proof.Sub.PreExec
