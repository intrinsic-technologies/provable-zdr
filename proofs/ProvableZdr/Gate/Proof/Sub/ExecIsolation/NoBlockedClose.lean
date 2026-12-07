import ProvableZdr.Gate.Proof.Sub.ExecIsolation.SetupFrames
import ProvableZdr.Gate.Proof.Machine.Fields.IoctlPending
import ProvableZdr.Gate.Proof.FaithfulPrefix
import ProvableZdr.Gate.Proof.Machine.Invariant
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-!
# PID 1 is never blocked in `close` (`pid1NoBlockedClose`)

The engine fact behind `Pid1NoBlockedClose`, in the shape of the main proof's `Coverage.IoctlPending`
(`Contracts/Coverage/IoctlPhase.lean`, `Machine/IoctlPending.lean`, `Machine/Fields/IoctlPending.lean`)
with the `close` number 3 in place of the NSM `ioctl`'s 16:

* a saved PID-1 entry with number 3 belongs to the selected pending task (`ClosePending`);
* boot has no saved entry;
* a framed decision (`Coverage.CtxFrame`) only keeps such an entry: a non-reply keeps the selected
  pending task exactly (`CallSetup.pending_nonreply_frame`), and the reply runs `close`, a
  `Handler.returning` handler (`Files.dispatch_return`), whose returning completion leaves PID 1 in
  user mode or later, never pending or blocked (`returns_settled`, through
  `Coverage.Kept.default_delivery`);
* a new entry comes from PID 1's `SYSCALL` at the one `close` site `0x400232`, which leaves PID 1
  selected (`SyscallSites.pending_entry .close`).

The field holds at every invariant state (`Invariant.inductSource`), so a blocked PID-1 entry never
has number 3. No PID-1 census is needed.
-/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation.SetupFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- A saved PID-1 `close` entry belongs to the selected pending task (the `IoctlPending` shape for
number 3). -/
def ClosePending (s : KernelState) : Prop :=
  ∀ {task entry}, s.external.task? pid1 = some task → Engine.syscallNumber entry.context = 3 →
    (task.phase = .syscall entry ∨ ∃ w, task.phase = .blocked entry w) →
    s.external.current = some pid1 ∧ task.phase = .syscall entry

theorem ClosePending.boot {b s} (loaded : sBoot installed gateElf b = some s) : ClosePending s := by
  obtain ⟨task, found, live⟩ := (boot_pid1_process loaded).2
  intro t entry row _ saved
  cases Option.some.inj (found.symm.trans row)
  rw [live] at saved
  rcases saved with impossible | ⟨_, impossible⟩ <;> contradiction

theorem ClosePending.of_same {s u : KernelState} (old : ClosePending s)
    (task : u.external.task? pid1 = s.external.task? pid1)
    (current : u.external.current = s.external.current) : ClosePending u := by
  intro t e row number saved
  obtain ⟨selected, pending⟩ := old (task ▸ row) number saved
  exact ⟨current.trans selected, pending⟩

/-- Copy of the private `Coverage.resumed_ready` (`Contracts/Coverage/ReplyWalk.lean`). -/
private theorem resumed_ready' {s : KernelState} {r : Syscalls.Result} {t : Tid}
    (ready : Files.DeliveryReady r.kernel) (c : KernelData.PendingSyscall r.kernel t)
    (context : Machine.ThreadContext) :
    Files.DeliveryReady (Engine.resumeSyscall {s with external := r.kernel} c context).external := by
  refine ⟨ready.root, ?_, ready.actions⟩
  change ((r.kernel.setTask t {c.task with phase := .user}).task? pid1).map _ = _
  rw [task?_setTask]
  split
  · subst t
    have old := ready.init
    rw [show r.kernel.task? pid1 = some c.task from Option.get_mem c.present] at old
    exact old
  · exact ready.init

/-- A returning completion of PID 1's call leaves PID 1 neither pending nor blocked: the caller is
set to user mode, and default signal delivery keeps PID 1's phase (`Pid1Kept`). -/
theorem returns_settled {s u : KernelState} {r : Syscalls.Result} {v es}
    (ready : Files.DeliveryReady r.kernel) (out : r.outcome = .returns v)
    (ran : Engine.completeSyscall P s pid1 r = .next u es) {task : Task}
    (found : u.external.task? pid1 = some task) {entry : SyscallEntry} :
    ¬ (task.phase = .syscall entry ∨ ∃ w, task.phase = .blocked entry w) := by
  simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
  split at ran <;> try contradiction
  split at ran
  · exact absurd ran ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
  cases caller : r.kernel.pendingSyscall? pid1 with
  | none => simp [caller] at ran
  | some c =>
    simp only [caller] at ran
    have kept := Coverage.Kept.default_delivery (resumed_ready' ready c _) ran
    obtain ⟨old, was, phase⟩ := kept.saved task found
    have resumed : (Engine.resumeSyscall {s with external := r.kernel} c
        (Engine.returnFromSyscall c.entry v)).external.task? pid1 =
          some {c.task with phase := .user} := by
      simp [Engine.resumeSyscall, task?_setTask]
    cases Option.some.inj (resumed.symm.trans was)
    rintro (pend | ⟨w, blocked⟩)
    · simp [Coverage.PhaseKept, pend] at phase
    · simp [Coverage.PhaseKept, blocked] at phase

/-- PID 1's pending `close` reply leaves PID 1 neither pending nor blocked. -/
theorem replySettled {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (p : KernelData.PendingSyscall s.external pid1) (pending : s.external.pendingSyscall? pid1 = some p)
    (number : Engine.syscallNumber p.entry.context = 3)
    (step : Engine.step P s (.reply answers) = .next u es) {task : Task}
    (found : u.external.task? pid1 = some task) {entry : SyscallEntry} :
    ¬ (task.phase = .syscall entry ∨ ∃ w, task.phase = .blocked entry w) := by
  have before : s.external.task? pid1 = some p.task := Option.get_mem p.present
  obtain ⟨r, ran, done_⟩ := Contracts.Attempt.reply_exec pending (mi.seccomp _ _ before) step
  have which : LinuxUser.Syscalls.catalog.lookup 3 =
      some (LinuxUser.Syscalls.Handler.returning fun a =>
        LinuxUser.Syscalls.Files.Close.execute (LinuxUser.Syscalls.Files.Close.Arguments.decode a)) := rfl
  obtain ⟨_, _, _, _, _, out, _, _⟩ := ProvableZdr.Gate.Proof.Files.dispatch_return which (number ▸ ran)
  have handled := (Pid1Phase.handler_kept inv mi pending ran).1
  exact returns_settled handled.2.1 out done_ found

/-- A framed decision can only retain a saved `close`: a reply ends it, and any accepted non-reply
keeps the selected pending task exactly. -/
theorem ClosePending.of_frame {h s w u d es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (old : ClosePending s) (frame : Coverage.CtxFrame s u) (step : Engine.step P s d = .next u es) :
    ClosePending u := by
  intro t entry row nr saved
  obtain ⟨prior, was, kept | ⟨_, parked⟩⟩ := frame.task t row
  · have previous : prior.phase = .syscall entry ∨ ∃ w, prior.phase = .blocked entry w := by
      rcases saved with pending | ⟨wait, blocked⟩
      · rw [pending] at kept
        exact kept
      · rw [blocked] at kept
        rcases kept with waiting | ⟨pending, _⟩
        · exact .inr waiting
        · exact .inl pending
    obtain ⟨current, pending⟩ := old was nr previous
    by_cases response : ∃ a, d = .reply a
    · obtain ⟨answers, rfl⟩ := response
      obtain ⟨ref, hit, _, eq⟩ := pendingSyscall?_of current was pending
      exact (replySettled inv mi ref hit (eq ▸ nr) step row saved).elim
    · obtain ⟨active, same, _⟩ := CallSetup.pending_nonreply_frame current was pending
        (fun a eq => response ⟨a, eq⟩) step
      cases Option.some.inj (same.symm.trans row)
      exact ⟨active, pending⟩
  · rcases saved with calling | ⟨wait, blocked⟩ <;> simp_all

/-- A newly issued measured `close` executes the one `close` SYSCALL row with PID 1 still
selected (a copy of `Coverage.IoctlPending.issueCurrent` with the `close` site). -/
theorem closeCurrent {h s w u es i entry} (inv : Invariant installed h s w) (sel : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es)
    (ret : entry.returnPoint.rip = s.RIP + 2) (measured : Coverage.MeasuredEntry entry)
    (nr : Engine.syscallNumber entry.context = 3) : u.external.current = some pid1 := by
  obtain ⟨pc, returnPC, regs, _⟩ := measured
  have row := regs.row
  rw [nr] at row
  have only : ∀ r ∈ Coverage.syscallRows, r.2 = 3 → r.1 = 0x400232 := by decide
  have wherePC : pc = 0x400232 := BitVec.eq_of_toNat_eq (only _ row rfl)
  have ip : s.RIP = (0x400232 : BitVec 64) := by
    have eq := congrArg (fun p : BitVec 64 => p - 2) (ret.symm.trans returnPC)
    rw [wherePC] at eq
    simp only [BitVec.add_sub_cancel] at eq
    exact eq.trans (by rfl)
  obtain ⟨next, _, _, run, current, _⟩ :=
    SyscallSites.pending_entry .close inv.endpoint.refined.machine sel ip i
  cases (Step.Result.next.inj (run.symm.trans step)).1
  exact current

/-- An instruction of PID 1 can create a pending `close` only at the measured `close` row. -/
private theorem run_step {h s w u es i} (inv : Invariant installed h s w) (mi : MachineInv s)
    (old : ClosePending s) (ctx : Coverage.Pid1Ctx u) (step : Engine.step P s (.run i) = .next u es) :
    ClosePending u := by
  intro t e found nr saved
  by_cases selected : Control.selected s
  · rcases Census.run_pid1_direct inv selected step t found with
      user | ⟨entry, pending, issued⟩ | ⟨trap, trapped⟩ | ⟨work, exiting⟩
    · rcases saved with calling | ⟨_, blocked⟩ <;> simp_all
    · rw [pending] at saved
      rcases saved with equal | ⟨_, impossible⟩
      · cases Task.Phase.syscall.inj equal
        have measured := ctx.2 t found
        rw [pending] at measured
        exact ⟨closeCurrent inv selected step issued.ret measured nr, pending⟩
      · contradiction
    · rcases saved with calling | ⟨_, blocked⟩ <;> simp_all
    · rcases saved with calling | ⟨_, blocked⟩ <;> simp_all
  · exact ClosePending.of_frame inv mi old (Pid1Phase.run_other inv mi selected step) step found nr
      saved

/-- `ClosePending` across every accepted decision. -/
theorem ClosePending.step {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (old : ClosePending s) (accepted : Engine.step P s d = .next u es) : ClosePending u := by
  cases d with
  | run i =>
    exact run_step inv mi old
      (Census.ctx_step_direct inv mi (Pid1Phase.prior_transfers inv)
        inv.sourceFacts.extra.pid1Frames.2.2.2.2.1
        (fun {tid answers} => MachineInv.resume_send_source (tid := tid) (answers := answers) mi)
        accepted) accepted
  | reply answers => exact ClosePending.of_frame inv mi old (Pid1Phase.reply inv mi accepted) accepted
  | resume tid answers =>
    exact ClosePending.of_frame inv mi old (Pid1Phase.resume inv mi accepted) accepted
  | schedule tid =>
    exact ClosePending.of_frame inv mi old (Pid1Phase.schedule inv mi accepted) accepted
  | network id event =>
    have view := Pid1View.network accepted
    intro t e row nr saved
    exact ClosePending.of_same old (view.task pid1) view.current row nr saved
  | trigger id answers => exact (Pid1Phase.trigger inv mi accepted).elim
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => exact (Pid1Phase.reapExternal inv mi accepted).elim

/-- `ClosePending` at every invariant state. -/
theorem closePending {h s w} (inv : Invariant installed h s w) : ClosePending s :=
  Invariant.inductSource (field := ClosePending) (fun _ loaded => ClosePending.boot loaded)
    (fun source held accepted => ClosePending.step source source.machineInv held accepted) inv

/-- PID 1 is never blocked in `close`. -/
theorem pid1NoBlockedClose : Pid1NoBlockedClose := by
  intro h s w task entry wait inv found phase three
  have pending :=
    (closePending inv found (BitVec.eq_of_toNat_eq three) (.inr ⟨wait, phase⟩)).2
  rw [phase] at pending
  cases pending

end ProvableZdr.Gate.Proof.Sub.ExecIsolation.SetupFrames
