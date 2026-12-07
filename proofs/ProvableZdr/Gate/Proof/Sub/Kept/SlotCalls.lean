import ProvableZdr.Gate.Proof.Sub.Kept.SlotCallsIssue
import ProvableZdr.Gate.Proof.Machine.Pid1Calls
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # The kernel's copy-out for PID 1's saved calls misses the child slot

`pending_slot` and `blocked_slot`: the user bytes the kernel writes when it completes PID 1's
saved syscall entry, or wakes its blocked wait, miss
`Sub.MTruncate.ChildSlotAddress` (`ACTIVE` and the child slot).

The set is fixed, so the proof is `Machine/Pid1Calls.lean` (the carrier of the stack-set bounds
`Extra.Pid1CallWrites`) without the `ProtByte` bookkeeping. `SlotWrites s` holds the bounds of
PID 1's pending and blocked entry at `s`. A history induction carries it: an entry is issued by
PID 1's selected `SYSCALL` (`slotBounds_at_issue`, `SlotCallsIssue.lean`) or kept from the source
(`Coverage.CtxFrame`). Only the NSM `ioctl` (16) reads memory, and it is never blocked
(`IoctlPending`); the edges that keep it keep PID 1's `.bss` (`Pid1Calls.bss_of_other`,
`Pid1Calls.bounds_transport`). A blocked entry's bounds become its wait's bounds through
`KernelStop.pid1_blocked_write_disjoint`.

The issue step takes the two operand facts of `SlotCallsIssue.lean` (`Operands`). -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.SlotCalls
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- The slot bounds of PID 1's pending and blocked entry. -/
structure SlotWrites (s : KernelState) : Prop where
  pending : ∀ task entry, s.external.task? pid1 = some task → task.phase = .syscall entry →
    Extra.CallWriteBounds Sub.MTruncate.ChildSlotAddress s entry
  blocked : ∀ task entry wait, s.external.task? pid1 = some task →
    task.phase = .blocked entry wait → Extra.CallWriteBounds Sub.MTruncate.ChildSlotAddress s entry

theorem SlotWrites.boot {b s} (loaded : sBoot installed gateElf b = some s) : SlotWrites s := by
  obtain ⟨_, init, hinit, huser⟩ := boot_pid1_process loaded
  refine ⟨fun task entry found phase => ?_, fun task entry wait found phase => ?_⟩
  all_goals
    obtain rfl := Option.some.inj (hinit.symm.trans found)
    rw [huser] at phase
    cases phase

/-- The blocked clause across one edge: a blocked entry at the target was blocked or saved
with the same entry at the source, and it is not the NSM `ioctl`. -/
theorem blocked_step {pre : List Edge} {s : KernelState} {w : Cursor} {d : Decision}
    {u : KernelState} {es : List Event} (inv : Invariant installed pre s w) (mi : MachineInv s)
    (old : SlotWrites s) (target : MachineInv u) (step : Engine.step P s d = .next u es) :
    ∀ task entry wait, u.external.task? pid1 = some task → task.phase = .blocked entry wait →
      Extra.CallWriteBounds Sub.MTruncate.ChildSlotAddress u entry := by
  intro task entry wait found phase
  have not16 : (Engine.syscallNumber entry.context).toNat ≠ 16 := by
    intro n16
    have := (target.ioctlPending found (BitVec.eq_of_toNat_eq (by simpa using n16))
      (.inr ⟨wait, phase⟩)).2
    rw [phase] at this; cases this
  have finish (prior : Extra.CallWriteBounds Sub.MTruncate.ChildSlotAddress s entry) :
      Extra.CallWriteBounds Sub.MTruncate.ChildSlotAddress u entry :=
    Pid1Calls.bounds_transport prior (fun n16 => (not16 n16).elim)
  have ofFrame (frame : Coverage.CtxFrame s u) :
      Extra.CallWriteBounds Sub.MTruncate.ChildSlotAddress u entry := by
    obtain ⟨prev, was, kept | ⟨_, parked⟩⟩ := frame.task task found
    · rw [phase] at kept
      rcases kept with ⟨w', blocked⟩ | ⟨calling, _⟩
      · exact finish (old.blocked prev entry w' was blocked)
      · exact finish (old.pending prev entry was calling)
    · rw [phase] at parked; cases parked
  cases d with
  | run inputs =>
    by_cases active : Control.selected s
    · rcases Census.pid1_run_row_or_syscall inv active step with
        row | ⟨t', e', lookup, ph', _⟩
      · have user0 := active.2
        rw [← row.task, found] at user0
        simp [phase, Task.Phase.isUser] at user0
      · obtain rfl := Option.some.inj (lookup.symm.trans found)
        rw [phase] at ph'; cases ph'
    · exact ofFrame (Pid1Phase.run_other inv mi active step)
  | schedule tid => exact ofFrame (Pid1Phase.schedule inv mi step)
  | reply answers => exact ofFrame (Pid1Phase.reply inv mi step)
  | resume tid answers => exact ofFrame (Pid1Phase.resume inv mi step)
  | network id event =>
    have v := Pid1View.network step
    exact finish (old.blocked task entry wait ((v.task pid1).symm.trans found) phase)
  | trigger id answers =>
    rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
    contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    obtain ⟨_, facts⟩ := mi.procs
    rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
    contradiction

/-- The pending clause across one edge (`Pid1Calls.pending_step` for the fixed set). -/
theorem pending_step {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (old : SlotWrites s)
    (issue : ∀ {i u es}, Control.selected s → s.RIP ∈ CallSetup.syscallPCs →
      Engine.step P s (.run i) = .next u es →
      ∃ task entry, u.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
        Extra.CallWriteBounds Sub.MTruncate.ChildSlotAddress u entry)
    (step : Engine.step P s d = .next u es) :
    ∀ task entry, u.external.task? pid1 = some task → task.phase = .syscall entry →
      Extra.CallWriteBounds Sub.MTruncate.ChildSlotAddress u entry := by
  intro task entry found phase
  have mi := src.machine
  have keptCase
      (nsm : ∀ old, s.external.task? pid1 = some old → old.phase = .syscall entry →
        Engine.syscallNumber entry.context = 16 → s.external.current = some pid1 →
        PrefixData s.external ∧ BssStep s.external u.external)
      {prev : Task} (was : s.external.task? pid1 = some prev)
      (kept : Coverage.PhaseKept prev.phase (.syscall entry)) :
      Extra.CallWriteBounds Sub.MTruncate.ChildSlotAddress u entry := by
    rcases kept with calling | ⟨w', blk⟩
    · refine Pid1Calls.bounds_transport (old.pending prev entry was calling) (fun n16 => ?_)
      have number : Engine.syscallNumber entry.context = 16 :=
        BitVec.eq_of_toNat_eq (by simpa using n16)
      exact nsm prev was calling number (mi.ioctlPending was number (.inl calling)).1
    · refine Pid1Calls.bounds_transport (old.blocked prev entry w' was blk) (fun n16 => ?_)
      have := (mi.ioctlPending was (BitVec.eq_of_toNat_eq (by simpa using n16)) (.inr ⟨w', blk⟩)).2
      rw [blk] at this; cases this
  have ofFrame
      (nsm : ∀ old, s.external.task? pid1 = some old → old.phase = .syscall entry →
        Engine.syscallNumber entry.context = 16 → s.external.current = some pid1 →
        PrefixData s.external ∧ BssStep s.external u.external)
      (frame : Coverage.CtxFrame s u) :
      Extra.CallWriteBounds Sub.MTruncate.ChildSlotAddress u entry := by
    obtain ⟨prev, was, kept | ⟨_, parked⟩⟩ := frame.task task found
    · rw [phase] at kept
      exact keptCase nsm was kept
    · rw [phase] at parked; cases parked
  have other (notRun : ∀ i, d = .run i → ¬ Control.selected s)
      (notReply : ∀ answers, d = .reply answers → s.external.current ≠ some pid1)
      (notResume : ∀ answers, d ≠ .resume pid1 answers) :
      ∀ old, s.external.task? pid1 = some old → old.phase = .syscall entry →
        Engine.syscallNumber entry.context = 16 → s.external.current = some pid1 →
        PrefixData s.external ∧ BssStep s.external u.external :=
    fun _ _ _ _ _ => Pid1Calls.bss_of_other src notRun notReply notResume step inv
  cases d with
  | run inputs =>
    by_cases active : Control.selected s
    · rcases Census.pid1_run_row_or_syscall inv active step with row | ⟨_, _, _, _, issued⟩
      · have user0 := active.2
        rw [← row.task, found] at user0
        simp [phase, Task.Phase.isUser] at user0
      · obtain ⟨t', e', found', phase', bounds⟩ := issue active issued.site step
        obtain rfl := Option.some.inj (found'.symm.trans found)
        obtain rfl := Task.Phase.syscall.inj (phase'.symm.trans phase)
        exact bounds
    · have notRun : ∀ i, Decision.run inputs = .run i → ¬ Control.selected s :=
        fun _ eq => by cases eq; exact active
      exact ofFrame (other notRun (fun _ eq => by cases eq) (fun _ eq => by cases eq))
        (Pid1Phase.run_other inv mi active step)
  | schedule tid =>
    have notRun : ∀ i, Decision.schedule tid = .run i → ¬ Control.selected s :=
      fun _ eq => by cases eq
    exact ofFrame (other notRun (fun _ eq => by cases eq) (fun _ eq => by cases eq))
      (Pid1Phase.schedule inv mi step)
  | network id event =>
    have notRun : ∀ i, Decision.network id event = .run i → ¬ Control.selected s :=
      fun _ eq => by cases eq
    have v := Pid1View.network step
    exact keptCase (other notRun (fun _ eq => by cases eq) (fun _ eq => by cases eq))
      ((v.task pid1).symm.trans found) (.inl phase)
  | trigger id answers =>
    rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
    contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    obtain ⟨_, facts⟩ := mi.procs
    rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
    contradiction
  | resume tid answers =>
    have notRun : ∀ i, Decision.resume tid answers = .run i → ¬ Control.selected s :=
      fun _ eq => by cases eq
    refine ofFrame (fun prev was calling number own => ?_) (Pid1Phase.resume inv mi step)
    by_cases self : tid = pid1
    · -- PID 1's resume needs PID 1 blocked, not calling.
      subst self
      obtain ⟨r, ran, rfl⟩ := Resume.resume_cases step
      have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
      obtain ⟨_, _, _, bfound, bphase, _, _⟩ :=
        Resume.resume_rows ready mi.sockets (ChildCases.reachedWaits inv mi pid1) ran
      obtain rfl := Option.some.inj (was.symm.trans bfound)
      rw [calling] at bphase; cases bphase
    · exact other notRun (fun _ eq => by cases eq) (fun _ eq => by cases eq; exact self rfl)
        prev was calling number own
  | reply answers =>
    refine ofFrame (fun prev was calling number own => ?_) (Pid1Phase.reply inv mi step)
    -- PID 1's own NSM reply returns it to user mode.
    obtain ⟨ref, hit, _, eq⟩ := pendingSyscall?_of own was calling
    have user := (Coverage.IoctlPending.replySelected inv mi ref hit (eq ▸ number) step).2
    rw [found] at user
    simp [phase, Task.Phase.isUser] at user

/-- The source facts at the source of the last edge. -/
theorem lastSource {pre : List Edge} {e : Edge} {s : KernelState} (src : SourceFacts (pre ++ [e]) s) :
    SourceFacts pre e.before := by
  obtain ⟨⟨mi, extra⟩, _⟩ := src.past (pre := pre) (x := e) (tail := []) (by simp)
  exact ⟨mi, extra, fun {p x xs} eq => src.past (pre := p) (x := x) (tail := xs ++ [e]) (by simp [eq])⟩

/-- The slot bounds of PID 1's pending and blocked entry at every invariant state. -/
theorem slotWrites (ops : Operands) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    SlotWrites s := by
  have hreach := inv.reached
  induction hreach generalizing w with
  | boot _ loaded => exact SlotWrites.boot loaded
  | @snoc pre s0 d s1 es _ step ih =>
    obtain ⟨w0, inv0Raw⟩ := inv.prefix pre.length ⟨s0, d, s1, es⟩ (by simp)
    have inv0 : Invariant installed pre s0 w0 := by simpa using inv0Raw
    have src0 : SourceFacts pre s0 := lastSource (e := ⟨s0, d, s1, es⟩) src
    have old := ih inv0 src0
    exact ⟨pending_step inv0 src0 old (fun on site ran => slotBounds_at_issue ops inv0 src0 on site ran)
      step, blocked_step inv0 src0.machine old src.machine step⟩

/-! ## The two requested forms -/

/-- The kernel's copy-out for PID 1's saved (pending) syscall misses the child slot. -/
theorem pending_slot (ops : Operands) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    {task entry} (found : s.external.task? pid1 = some task) (phase : task.phase = .syscall entry) :
    Extra.CallWriteBounds Sub.MTruncate.ChildSlotAddress s entry :=
  (slotWrites ops inv src).pending task entry found phase

/-- The kernel's write when it wakes PID 1's blocked wait misses the child slot. -/
theorem blocked_slot (ops : Operands) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    {task entry wait} (found : s.external.task? pid1 = some task)
    (phase : task.phase = .blocked entry wait) :
    PrefixResume.WaitWriteDisjoint Sub.MTruncate.ChildSlotAddress pid1 wait :=
  src.extra.stop.pid1_blocked_write_disjoint found phase
    ((slotWrites ops inv src).blocked task entry wait found phase)

/-- The selected-call form `avoidRel_nonPid1Run` takes (`Kept.SlotCallsApart`'s first clause). -/
theorem pendingCall_slot (ops : Operands) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (call : KernelData.PendingSyscall s.external pid1) :
    AvoidRel.SyscallWriteDisjoint Sub.MTruncate.ChildSlotAddress s.external
      (Engine.syscallNumber call.entry.context) (Engine.syscallArguments call.entry.context) := by
  obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
  exact pending_slot ops inv src found phase

end ProvableZdr.Gate.Proof.Sub.Kept.SlotCalls
