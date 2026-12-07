import ProvableZdr.Gate.Proof.Machine.Extra.KernelStopSource
import ProvableZdr.Gate.Proof.Machine.IoctlPending
import ProvableZdr.Gate.Proof.Pid1Prov.Wait4Selector
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # PID 1's saved-call write bounds across one edge

A PID-1 syscall entry saved at the target was either issued by this edge (PID 1's selected
`SYSCALL`, the `issue` premise) or the source held the same entry, saved or blocked (PID 1's
context frames, `Coverage.PhaseKept`). In the second case PID 1 is not running user code, so the
edge records no PID-1 instruction and the protected slots `ProtByte` are unchanged
(`CallSetup.stackChange` is `.keep`). A saved entry's bounds are the source's pending clause; a
blocked entry's bounds come from the archive (`blocked_bounds`). The bounds read only the entry's
number and arguments, except for the NSM `ioctl` (16), which also reads the request in PID 1's
`.bss`; a saved NSM `ioctl` is never blocked (`IoctlPending`), every edge that keeps it keeps that
memory (`BssStep`), and PID 1's own reply to it returns to user mode
(`IoctlPending.replySelected`). The wait bounds of a blocked entry are the projection of
the entry's bounds (`pid1_blocked_write_disjoint_at`, through `stop_step`).
-/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

namespace Pid1Calls

/-- The bounds of a saved entry read the state only for the NSM `ioctl` (16). -/
theorem bounds_transport {Q : Nat → Prop} {s u : KernelState} {entry : SyscallEntry}
    (bounds : Extra.CallWriteBounds Q s entry)
    (nsm : (Engine.syscallNumber entry.context).toNat = 16 →
      PrefixData s.external ∧ BssStep s.external u.external) :
    Extra.CallWriteBounds Q u entry := by
  unfold Extra.CallWriteBounds AvoidRel.SyscallWriteDisjoint at bounds ⊢
  by_cases n16 : (Engine.syscallNumber entry.context).toNat = 16
  · obtain ⟨pk, bss⟩ := nsm n16
    rw [n16] at bounds ⊢
    exact PrefixTransfers.NsmWriteDisjoint.of_bss pk bss bounds
  · revert bounds
    split <;> first | exact id | exact (n16 ‹_›).elim

/-- An edge that is not PID 1's selected run keeps the protected slots. -/
theorem prot_keep {h : List Edge} {s : KernelState} {d : Decision} {u : KernelState}
    {es : List Event} (notRun : ∀ i, d = .run i → ¬ Control.selected s) :
    Extra.ProtByte (h ++ [⟨s, d, u, es⟩]) = Extra.ProtByte h := by
  have keep : stackChange ⟨s, d, u, es⟩ = .keep := by
    cases d with
    | run i =>
      have off := notRun i rfl
      simp only [stackChange, off, false_and, ite_false]
    | _ => exact stackChange_of_nonrun (fun i eq => by cases eq)
  funext a
  simp only [Extra.ProtByte, Extra.PhaseFrameLive, callStack_snoc, keep, adjustStack]

/-- The `.bss` frame of an edge other than PID 1's selected run, reply and resume. -/
theorem bss_of_other {h s w d u es} (src : SourceFacts h s)
    (notRun : ∀ i, d = .run i → ¬ Control.selected s)
    (notReply : ∀ answers, d = .reply answers → s.external.current ≠ some pid1)
    (notResume : ∀ answers, d ≠ .resume pid1 answers)
    (step : Engine.step P s d = .next u es) (_inv : Invariant installed h s w) :
    PrefixData s.external ∧ BssStep s.external u.external := by
  have pk := src.extra.prefixData src.machine
  obtain ⟨rel, _⟩ := avoidRel_nonPid1Run (Q := fun _ => True) pk src.extra.noKvmDevice
    src.machine notRun
    (fun answers _ eq cur _ => (notReply answers eq cur).elim)
    (fun answers _ _ _ eq _ _ => (notResume answers eq).elim) step
  exact ⟨pk, rel.bssAll (fun _ => trivial) pk⟩

/-! ## The blocked clause -/

/-- The bounds of PID 1's blocked entry, at history `h`. -/
def BlockedBounds (h : List Edge) (s : KernelState) : Prop :=
  ∀ task entry wait, s.external.task? pid1 = some task → task.phase = .blocked entry wait →
    Extra.CallWriteBounds (Extra.ProtByte h) s entry

/-- A blocked PID-1 entry at the target was blocked or saved with the same entry at the source,
and its bounds carry over: the edge is not PID 1's selected run (which leaves PID 1 in user mode or
calling), so `ProtByte` is kept, and a blocked entry is not the NSM `ioctl` (`IoctlPending`). -/
theorem blocked_bounds_step {pre : List Edge} {s : KernelState} {w : Cursor} {d : Decision}
    {u : KernelState} {es : List Event} (inv : Invariant installed pre s w) (mi : MachineInv s)
    (pending : ∀ task entry, s.external.task? pid1 = some task → task.phase = .syscall entry →
      Extra.CallWriteBounds (Extra.ProtByte pre) s entry)
    (old : BlockedBounds pre s) (target : MachineInv u)
    (step : Engine.step P s d = .next u es) : BlockedBounds (pre ++ [⟨s, d, u, es⟩]) u := by
  intro task entry wait found phase
  have not16 : (Engine.syscallNumber entry.context).toNat ≠ 16 := by
    intro n16
    have := (target.ioctlPending found (BitVec.eq_of_toNat_eq (by simpa using n16))
      (.inr ⟨wait, phase⟩)).2
    rw [phase] at this; cases this
  have finish (notRun : ∀ i, d = .run i → ¬ Control.selected s)
      (prior : Extra.CallWriteBounds (Extra.ProtByte pre) s entry) :
      Extra.CallWriteBounds (Extra.ProtByte (pre ++ [⟨s, d, u, es⟩])) u entry := by
    rw [prot_keep notRun]
    exact bounds_transport prior (fun n16 => (not16 n16).elim)
  have ofFrame (notRun : ∀ i, d = .run i → ¬ Control.selected s) (frame : Coverage.CtxFrame s u) :
      Extra.CallWriteBounds (Extra.ProtByte (pre ++ [⟨s, d, u, es⟩])) u entry := by
    obtain ⟨prev, was, kept | ⟨_, parked⟩⟩ := frame.task task found
    · rw [phase] at kept
      rcases kept with ⟨w', blocked⟩ | ⟨calling, _⟩
      · exact finish notRun (old prev entry w' was blocked)
      · exact finish notRun (pending prev entry was calling)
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
    · exact ofFrame (fun _ eq => by cases eq; exact active) (Pid1Phase.run_other inv mi active step)
  | schedule tid => exact ofFrame (fun _ eq => by cases eq) (Pid1Phase.schedule inv mi step)
  | reply answers => exact ofFrame (fun _ eq => by cases eq) (Pid1Phase.reply inv mi step)
  | resume tid answers => exact ofFrame (fun _ eq => by cases eq) (Pid1Phase.resume inv mi step)
  | network id event =>
    have v := Pid1View.network step
    exact finish (fun _ eq => by cases eq) (old task entry wait ((v.task pid1).symm.trans found) phase)
  | trigger id answers =>
    rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
    contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    obtain ⟨_, facts⟩ := mi.procs
    rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
    contradiction

/-- The bounds of PID 1's blocked entry at every invariant state, from the archive: each earlier
edge's source carries the pending clause (`InvariantExtra.pid1Calls`), and `blocked_bounds_step`
carries a blocked entry's bounds from its blocking reply onwards. -/
theorem blocked_bounds {h s w} (inv : Invariant installed h s w) (mi : MachineInv s)
    (past : History.EarlierAt Held h) : BlockedBounds h s := by
  have hreach := inv.reached
  induction hreach generalizing w with
  | boot _ loaded =>
    intro task entry wait found phase
    obtain ⟨_, init, hinit, huser⟩ := boot_pid1_process loaded
    obtain rfl := Option.some.inj (hinit.symm.trans found)
    rw [huser] at phase
    cases phase
  | @snoc pre s0 d s1 es _ step ih =>
    obtain ⟨w0, inv0Raw⟩ := inv.prefix pre.length ⟨s0, d, s1, es⟩ (by simp)
    have inv0 : Invariant installed pre s0 w0 := by simpa using inv0Raw
    have held0 : Held pre s0 := (past (pre := pre) (x := ⟨s0, d, s1, es⟩) (tail := []) (by simp)).1
    have past0 : History.EarlierAt Held pre := by
      intro p x t split
      exact past (pre := p) (x := x) (tail := t ++ [⟨s0, d, s1, es⟩]) (by simp [split])
    exact blocked_bounds_step inv0 held0.1 held0.2.pid1Calls.pending (ih inv0 held0.1 past0) mi step

/-- The blocked row of the target's `KernelStop` (`stop_step`, `ParentWaitArgs`) turns a blocked
PID-1 entry's write bounds into the bounds of its wait (`KernelStop.pid1_blocked_write_disjoint`). -/
theorem pid1_blocked_write_disjoint_at {h s w d u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (target : MachineInv u) (step : Engine.step P s d = .next u es)
    {Q : Nat → Prop} {task entry wait} (found : u.external.task? pid1 = some task)
    (phase : task.phase = .blocked entry wait) (bounds : Extra.CallWriteBounds Q u entry) :
    PrefixResume.WaitWriteDisjoint Q pid1 wait :=
  (InvariantExtra.stop_step_from_source Pid1Prov.wait4NotAnyAtIssue inv src target step).pid1_blocked_write_disjoint found phase bounds

/-- The blocked clause of `Pid1CallWrites` across one edge. -/
theorem blocked_step {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (target : MachineInv u) (step : Engine.step P s d = .next u es) :
    ∀ task entry wait, u.external.task? pid1 = some task → task.phase = .blocked entry wait →
      PrefixResume.WaitWriteDisjoint (Extra.ProtByte (h ++ [⟨s, d, u, es⟩])) pid1 wait := by
  intro task entry wait found phase
  have bounds := blocked_bounds_step inv src.machine src.extra.pid1Calls.pending
    (blocked_bounds inv src.machine src.past) target step task entry wait found phase
  exact pid1_blocked_write_disjoint_at inv src target step found phase bounds

/-- The pending clause of `Pid1CallWrites` across one edge. -/
theorem pending_step {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (issue : ∀ {i u es}, Control.selected s → s.RIP ∈ CallSetup.syscallPCs →
      Engine.step P s (.run i) = .next u es →
      ∃ task entry, u.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
        Extra.CallWriteBounds (Extra.ProtByte (h ++ [⟨s, .run i, u, es⟩])) u entry)
    (step : Engine.step P s d = .next u es) :
    ∀ task entry, u.external.task? pid1 = some task → task.phase = .syscall entry →
      Extra.CallWriteBounds (Extra.ProtByte (h ++ [⟨s, d, u, es⟩])) u entry := by
  intro task entry found phase
  have mi := src.machine
  have blocked := blocked_bounds inv mi src.past
  have keptCase (notRun : ∀ i, d = .run i → ¬ Control.selected s)
      (nsm : ∀ old, s.external.task? pid1 = some old → old.phase = .syscall entry →
        Engine.syscallNumber entry.context = 16 → s.external.current = some pid1 →
        PrefixData s.external ∧ BssStep s.external u.external)
      {old : Task} (was : s.external.task? pid1 = some old)
      (kept : Coverage.PhaseKept old.phase (.syscall entry)) :
      Extra.CallWriteBounds (Extra.ProtByte (h ++ [⟨s, d, u, es⟩])) u entry := by
    rw [prot_keep notRun]
    rcases kept with calling | ⟨w', blk⟩
    · refine bounds_transport (src.extra.pid1Calls.pending old entry was calling) (fun n16 => ?_)
      have number : Engine.syscallNumber entry.context = 16 :=
        BitVec.eq_of_toNat_eq (by simpa using n16)
      exact nsm old was calling number (mi.ioctlPending was number (.inl calling)).1
    · refine bounds_transport (blocked old entry w' was blk) (fun n16 => ?_)
      have := (mi.ioctlPending was (BitVec.eq_of_toNat_eq (by simpa using n16)) (.inr ⟨w', blk⟩)).2
      rw [blk] at this; cases this
  have ofFrame (notRun : ∀ i, d = .run i → ¬ Control.selected s)
      (nsm : ∀ old, s.external.task? pid1 = some old → old.phase = .syscall entry →
        Engine.syscallNumber entry.context = 16 → s.external.current = some pid1 →
        PrefixData s.external ∧ BssStep s.external u.external)
      (frame : Coverage.CtxFrame s u) :
      Extra.CallWriteBounds (Extra.ProtByte (h ++ [⟨s, d, u, es⟩])) u entry := by
    obtain ⟨old, was, kept | ⟨_, parked⟩⟩ := frame.task task found
    · rw [phase] at kept
      exact keptCase notRun nsm was kept
    · rw [phase] at parked; cases parked
  have other (notRun : ∀ i, d = .run i → ¬ Control.selected s)
      (notReply : ∀ answers, d = .reply answers → s.external.current ≠ some pid1)
      (notResume : ∀ answers, d ≠ .resume pid1 answers) :
      ∀ old, s.external.task? pid1 = some old → old.phase = .syscall entry →
        Engine.syscallNumber entry.context = 16 → s.external.current = some pid1 →
        PrefixData s.external ∧ BssStep s.external u.external :=
    fun _ _ _ _ _ => bss_of_other src notRun notReply notResume step inv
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
      exact ofFrame notRun (other notRun (fun _ eq => by cases eq) (fun _ eq => by cases eq))
        (Pid1Phase.run_other inv mi active step)
  | schedule tid =>
    have notRun : ∀ i, Decision.schedule tid = .run i → ¬ Control.selected s :=
      fun _ eq => by cases eq
    exact ofFrame notRun (other notRun (fun _ eq => by cases eq) (fun _ eq => by cases eq))
      (Pid1Phase.schedule inv mi step)
  | network id event =>
    have notRun : ∀ i, Decision.network id event = .run i → ¬ Control.selected s :=
      fun _ eq => by cases eq
    have v := Pid1View.network step
    exact keptCase notRun (other notRun (fun _ eq => by cases eq) (fun _ eq => by cases eq))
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
    refine ofFrame notRun (fun old was calling number own => ?_) (Pid1Phase.resume inv mi step)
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
        old was calling number own
  | reply answers =>
    have notRun : ∀ i, Decision.reply answers = .run i → ¬ Control.selected s :=
      fun _ eq => by cases eq
    refine ofFrame notRun (fun old was calling number own => ?_) (Pid1Phase.reply inv mi step)
    -- PID 1's own NSM reply returns it to user mode.
    obtain ⟨ref, hit, _, eq⟩ := pendingSyscall?_of own was calling
    have user := (Coverage.IoctlPending.replySelected inv mi ref hit (eq ▸ number) step).2
    rw [found] at user
    simp [phase, Task.Phase.isUser] at user

end Pid1Calls

namespace InvariantExtra

/-- The carried PID-1 write bounds across one accepted edge: the pending clause is
`Pid1Calls.pending_step`, the blocked clause `Pid1Calls.blocked_step`. -/
theorem pid1Calls_step {h : List Edge} {s : KernelState} {w : Cursor} {d : Decision}
    {u : KernelState} {es : List Event} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (issue : ∀ {i u es}, Control.selected s → s.RIP ∈ CallSetup.syscallPCs →
      Engine.step P s (.run i) = .next u es →
      ∃ task entry, u.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
        Extra.CallWriteBounds (Extra.ProtByte (h ++ [⟨s, .run i, u, es⟩])) u entry)
    (target : MachineInv u) (step : Engine.step P s d = .next u es) :
    Extra.Pid1CallWrites (h ++ [⟨s, d, u, es⟩]) u :=
  ⟨Pid1Calls.pending_step inv src issue step, Pid1Calls.blocked_step inv src target step⟩

end InvariantExtra

end ProvableZdr.Gate.Proof
