import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryAdmin
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryExit
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistorySignalRetry
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryStale
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Pid1Exact
import ProvableZdr.Gate.Proof.Machine.Extra

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The frame required of the native handler, before completion and signal delivery. -/
def Wait4Handler.All : Prop :=
  ∀ {h s w tid a r}, Invariant installed h s w → MachineInv s → DefaultChildSignal s.external →
    ∀ call : KernelData.PendingSyscall s.external tid,
      Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) a (Engine.cpuInfo P) = .ok r →
      Wait4Handler.Rows s.external r.kernel

private theorem peer_complete {s u : KernelState} {tid a r es} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (other : tid ≠ pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) a (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    (u.external.task? pid1).map Task.phase = (r.kernel.task? pid1).map Task.phase := by
  obtain ⟨init,found,group,_,_⟩ := mi.pid1.pid1Process.task
  obtain ⟨_,facts⟩ := mi.procs
  have hc : Receive.ChildCtx s.external :=
    ⟨mi.pid1.pid1Process.rootNamespace, ⟨_,found,group⟩, mi.defaultActions,
      fun sel => other (Option.some.inj (call.selected.symm.trans sel)),
      fun id t row ne eq => ne (congrArg ProcessId.leaderTid ((facts.leaders _ _ row).symm.trans eq))⟩
  obtain ⟨kept,noRestore⟩ :=
    (privconst% ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept ProvableZdr.Gate.Proof.Receive.childReplyHandler_keep)
      mi hc call other ran
  exact KernelFrame.child_completion_pid1_exact (kept.ctx hc) other noRestore done_

/-- Completion preserves a peer's handler frame. Exit notification also keeps the
parent's phase when SIGCHLD retains its boot disposition. -/
private theorem peer_reply_phase (handlers : Wait4Handler.All) {h s w u a es}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sig : DefaultChildSignal s.external) (off : s.external.current ≠ some pid1)
    (step : Engine.step P s (.reply a) = .next u es) :
    (u.external.task? pid1).map Task.phase = (s.external.task? pid1).map Task.phase := by
  cases KernelFrame.reply src.machine step with
  | syscall call r _ ran done_ =>
    have other := fun eq => off (call.selected.trans (congrArg some eq))
    exact (peer_complete src.machine call other ran done_).trans ((handlers inv src.machine sig call ran).phase off)
  | exit r cur row phase ran done_ =>
    exact exit_parent_phase inv src.extra.stop src.machine sig (fun eq => off (cur.trans (congrArg some eq)))
      cur row phase ran done_
  | start _ found phase => exact (src.extra.prefixRest.noStarting _ _ _ _ found phase).elim

theorem DefaultChildSignal.step_of_handlers (handlers : Wait4Handler.All) {h s w u d es}
    (inv : Invariant installed h s w) (mi : MachineInv s) (old : DefaultChildSignal s.external)
    (step : Engine.step P s d = .next u es) : DefaultChildSignal u.external := by
  cases d with
  | run _ => exact old.run mi step
  | schedule _ => exact old.schedule_rows (KernelFrame.schedule mi step).rows
  | resume _ _ => exact old.resume mi step
  | network _ _ => exact old.network step
  | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact (KernelFrame.accepted mi step).elim
  | reply _ =>
    cases KernelFrame.reply mi step with
    | syscall call r _ ran =>
      have after : KernelFrame.Completion r.kernel u.external := by assumption
      exact ((handlers inv mi old call ran).disposition old).schedule_rows after.rows
    | exit _ _ _ _ _ _ stage _ _ _ _ _ after => exact (old.departs stage).schedule_rows after.rows
    | start _ _ _ _ _ _ _ _ _ _ _ _ rows => exact old.schedule_rows rows

/-- Reconstruct the parent's disposition and selectors at every reached prefix. -/
theorem wait4_history_of_handlers (handlers : Wait4Handler.All) {h s w} (inv : Invariant installed h s w)
    (source : SourceFacts h s) :
    DefaultChildSignal s.external ∧ NoStaleWait s.external := by
  suffices allStates : ∀ {hist state}, Reached installed hist state →
      ∀ {v}, Invariant installed hist state v → SourceFacts hist state →
        DefaultChildSignal state.external ∧ NoStaleWait state.external by
    exact allStates inv.reached inv source
  intro hist state reach
  induction reach with
  | boot _ loaded => exact fun _ _ => ⟨.boot loaded, .boot loaded⟩
  | @snoc h s d u es _ step ih =>
    intro v next dst
    let edge : Edge := ⟨s,d,u,es⟩
    obtain ⟨prior,archive⟩ := next.prefix h.length edge (by simp [edge])
    have before : Invariant installed h s prior := by simpa [edge] using archive
    have held := (dst.past (pre := h) (x := edge) (tail := []) rfl).1
    have src : SourceFacts h s := ⟨held.1,held.2, fun {pre x tail} split =>
      dst.past (pre := pre) (x := x) (tail := tail ++ [edge]) (by simp [split,List.append_assoc,edge])⟩
    obtain ⟨sig,old⟩ := ih before src
    refine ⟨sig.step_of_handlers handlers before src.machine step,
      noStale_step_of_peer_reply before src.machine src.extra.stop dst.extra.stop old step ?_⟩
    rintro a rfl off
    exact old.of_phases (peer_reply_phase handlers before src sig off step)

/-- A blocked parent stays off the CPU. Every decision except its own retry
preserves its blocked phase, including child exit notification. -/
theorem wait4_blocked_kept_of_handlers (handlers : Wait4Handler.All) {h s w d u es}
    {task : Task} {entry : SyscallEntry} {wait : Wait} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) (found : s.external.task? pid1 = some task)
    (blocked : task.phase = .blocked entry wait) (other : ∀ a, d ≠ .resume pid1 a) :
    ∃ next, u.external.task? pid1 = some next ∧ Coverage.Carries next.phase entry := by
  obtain ⟨_,procs⟩ := src.machine.procs
  have off := Procs.blocked_off_current procs.tasks found blocked
  have kept : (u.external.task? pid1).map Task.phase = (s.external.task? pid1).map Task.phase := by
    cases d with
    | run i => exact run_peer_phase src.machine off step
    | schedule tid => exact schedule_saved_phase src.machine found (by rw [blocked]; rfl) step
    | resume tid a =>
      exact PeerWait.resume_phase src.machine (fun eq => other a (eq ▸ rfl)) step
    | reply a =>
      exact peer_reply_phase handlers inv src (wait4_history_of_handlers handlers inv src).1 off step
    | network id v =>
      obtain ⟨tasks,_,_,_⟩ := network_child_tables step
      simp only [KernelData.task?,tasks]
    | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact (KernelFrame.accepted src.machine step).elim
  rw [found,Option.map_some,blocked] at kept
  obtain ⟨next,now,phase⟩ := Option.map_eq_some_iff.mp kept
  exact ⟨next,now,.inr (.inl ⟨wait,phase⟩)⟩

theorem wait4_release_of_handlers (handlers : Wait4Handler.All) {h w} (e : Edge)
    (inv : Invariant installed h e.before w) (src : SourceFacts h e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events) :
    ∀ t entry, e.before.external.task? pid1 = some t → entryOf t.phase = some entry →
      Engine.syscallNumber entry.context = 61 → ∀ next, e.after.external.task? pid1 = some next →
      entryOf next.phase = none → CompletedWait4 e := by
  obtain ⟨s,d,u,es⟩ := e
  have sig := (wait4_history_of_handlers handlers inv src).1
  apply wait4_release_of_peer_handlers src.extra.stop src.machine step
  · rintro a rfl off
    cases KernelFrame.reply src.machine step with
    | syscall call r _ ran done_ =>
      have other := fun eq => off (call.selected.trans (congrArg some eq))
      exact .of_phases ((peer_complete src.machine call other ran done_).trans ((handlers inv src.machine sig call ran).phase off))
    | exit r cur row phase ran done_ =>
      exact exit_keeps_entry inv src.extra.stop src.machine (fun eq => off (cur.trans (congrArg some eq))) cur row phase ran done_
    | start _ found phase => exact (src.extra.prefixRest.noStarting _ _ _ _ found phase).elim
  · rintro tid a rfl other
    exact .of_phases (PeerWait.resume_phase src.machine other step)

end ProvableZdr.Gate.Proof.Extra.KernelStop
