import ProvableZdr.Gate.Proof.Sub.KfSigkill.SessionRbxPartsBase
import ProvableZdr.Gate.Proof.Machine.IoctlPending
import ProvableZdr.Gate.Proof.Machine.Pid1Phase
import ProvableZdr.Gate.Proof.Machine.ChildCaseSteps
import ProvableZdr.Gate.Census.RunCensus
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # Kernel copy bounds from instruction issue to reply and retry

Adapted from Kept.CallsCarrier. The saved entry still names the issuing operands. For a saved
NSM ioctl, the transfer also preserves the request bytes using the prefix and no-KVM fields
of Parts. The operand proof receives the parts of its issuing state and every earlier source. -/

namespace ProvableZdr.Gate.Proof.KfSigkill.SavedCopies
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Sub.Kept SessionRbxParts
variable {Q : Nat → Prop}

def WriteBounds (Q : Nat → Prop) (s : KernelState) (entry : SyscallEntry) : Prop :=
  AvoidRel.SyscallWriteDisjoint Q s.external (Engine.syscallNumber entry.context)
    (Engine.syscallArguments entry.context)

/-- The bounds of a saved entry read the state only for the NSM `ioctl` (16). -/
private theorem transport {Q : Nat → Prop} {s u : KernelState} {entry : SyscallEntry}
    (bounds : WriteBounds Q s entry)
    (nsm : (Engine.syscallNumber entry.context).toNat = 16 →
      PrefixData s.external ∧ BssStep s.external u.external) :
    WriteBounds Q u entry := by
  unfold WriteBounds AvoidRel.SyscallWriteDisjoint at bounds ⊢
  by_cases n16 : (Engine.syscallNumber entry.context).toNat = 16
  · obtain ⟨pk, bss⟩ := nsm n16
    rw [n16] at bounds ⊢
    exact PrefixTransfers.NsmWriteDisjoint.of_bss pk bss bounds
  · revert bounds
    split <;> first | exact id | exact (n16 ‹_›).elim

/-- The bounds of every PID-1 `SYSCALL`'s saved entry. -/
def IssueBounds (Q : Nat → Prop) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Parts h s → Past h → Control.selected s →
    s.RIP ∈ CallSetup.syscallPCs → Engine.step P s (.run i) = .next u es →
    ∃ task entry, u.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
      WriteBounds Q u entry

open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- The `Q` bounds of PID 1's pending and blocked entry. -/
structure QWrites (Q : Nat → Prop) (s : KernelState) : Prop where
  pending : ∀ task entry, s.external.task? pid1 = some task → task.phase = .syscall entry →
    WriteBounds Q s entry
  blocked : ∀ task entry wait, s.external.task? pid1 = some task →
    task.phase = .blocked entry wait → WriteBounds Q s entry

theorem QWrites.boot {b s} (loaded : sBoot installed gateElf b = some s) : QWrites Q s := by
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
    (old : QWrites Q s) (target : MachineInv u) (step : Engine.step P s d = .next u es) :
    ∀ task entry wait, u.external.task? pid1 = some task → task.phase = .blocked entry wait →
      WriteBounds Q u entry := by
  intro task entry wait found phase
  have not16 : (Engine.syscallNumber entry.context).toNat ≠ 16 := by
    intro n16
    have := (target.ioctlPending found (BitVec.eq_of_toNat_eq (by simpa using n16))
      (.inr ⟨wait, phase⟩)).2
    rw [phase] at this; cases this
  have finish (prior : WriteBounds Q s entry) :
      WriteBounds Q u entry :=
    transport prior (fun n16 => (not16 n16).elim)
  have ofFrame (frame : Coverage.CtxFrame s u) :
      WriteBounds Q u entry := by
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
theorem pending_step {h s w d u es} (inv : Invariant installed h s w) (parts : Parts h s)
    (old : QWrites Q s)
    (issue : ∀ {i u es}, Control.selected s → s.RIP ∈ CallSetup.syscallPCs →
      Engine.step P s (.run i) = .next u es →
      ∃ task entry, u.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
        WriteBounds Q u entry)
    (step : Engine.step P s d = .next u es) :
    ∀ task entry, u.external.task? pid1 = some task → task.phase = .syscall entry →
      WriteBounds Q u entry := by
  intro task entry found phase
  have mi := parts.machine
  have keptCase
      (nsm : ∀ old, s.external.task? pid1 = some old → old.phase = .syscall entry →
        Engine.syscallNumber entry.context = 16 → s.external.current = some pid1 →
        PrefixData s.external ∧ BssStep s.external u.external)
      {prev : Task} (was : s.external.task? pid1 = some prev)
      (kept : Coverage.PhaseKept prev.phase (.syscall entry)) :
      WriteBounds Q u entry := by
    rcases kept with calling | ⟨w', blk⟩
    · refine transport (old.pending prev entry was calling) (fun n16 => ?_)
      have number : Engine.syscallNumber entry.context = 16 :=
        BitVec.eq_of_toNat_eq (by simpa using n16)
      exact nsm prev was calling number (mi.ioctlPending was number (.inl calling)).1
    · refine transport (old.blocked prev entry w' was blk) (fun n16 => ?_)
      have := (mi.ioctlPending was (BitVec.eq_of_toNat_eq (by simpa using n16)) (.inr ⟨w', blk⟩)).2
      rw [blk] at this; cases this
  have ofFrame
      (nsm : ∀ old, s.external.task? pid1 = some old → old.phase = .syscall entry →
        Engine.syscallNumber entry.context = 16 → s.external.current = some pid1 →
        PrefixData s.external ∧ BssStep s.external u.external)
      (frame : Coverage.CtxFrame s u) :
      WriteBounds Q u entry := by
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
    fun _ _ _ _ _ => by
      have pk := parts.prefixData
      obtain ⟨rel, _⟩ := avoidRel_nonPid1Run (Q := fun _ => True) pk parts.noKvm parts.machine notRun
        (fun answers _ eq cur _ => (notReply answers eq cur).elim)
        (fun answers _ _ _ eq _ _ => (notResume answers eq).elim) step
      exact ⟨pk, rel.bssAll (fun _ => trivial) pk⟩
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

/-- The `Q` bounds of PID 1's pending and blocked entry at every invariant state. -/
theorem qWrites (issue : IssueBounds Q) {h s w} (inv : Invariant installed h s w)
    (parts : Parts h s) (past : Past h) : QWrites Q s := by
  have hreach := inv.reached
  induction hreach generalizing w with
  | boot _ loaded => exact QWrites.boot loaded
  | @snoc pre s0 d s1 es _ step ih =>
    let e : Edge := ⟨s0, d, s1, es⟩
    obtain ⟨w0, inv0Raw⟩ := inv.prefix pre.length e (by simp [e])
    have inv0 : Invariant installed pre s0 w0 := by simpa [e] using inv0Raw
    have cut : pre ++ [e] = pre ++ e :: [] := rfl
    have parts0 : Parts pre s0 := past cut
    have before : Past pre := past_prefix past cut
    have old := ih inv0 parts0 before
    exact ⟨pending_step inv0 parts0 old (issue inv0 parts0 before) step,
      blocked_step inv0 parts0.machine old parts.machine step⟩

end ProvableZdr.Gate.Proof.KfSigkill.SavedCopies
