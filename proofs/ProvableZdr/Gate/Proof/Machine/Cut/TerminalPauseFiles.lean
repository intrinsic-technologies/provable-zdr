import ProvableZdr.Gate.Proof.Machine.Cut.TerminalPauseRun
import ProvableZdr.Gate.Proof.Machine.Cut.Interval
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Step
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Pause
import ProvableZdr.Gate.Contracts.Cleanup.Signals
import ProvableZdr.Gate.Proof.Files.ResumeSource
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # The file system across a decision with PID 1 at the pause cut and no child

With no gate child (`ProcessDomain s none`) and PID 1 at `Control.PauseGuardCut`, every accepted
decision keeps the file system:

* an instruction, a switch and a network turn keep it (`KernelFrame.run`, `KernelFrame.schedule`,
  `EngineProjection.network_view`);
* the only call a reply can complete is PID 1's pending `pause` (34), which only blocks it;
* PID 1, the only blocked task, waits on `.pause` with no signal pending, so every resume is
  rejected (`Cleanup.pid1_pause_reject_resume`).

So the inode clause of `terminalPause_of_frame` follows from the absent case of F2. -/

namespace ProvableZdr.Gate.Proof.Cut
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Census
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift

/-- F2 (`Sub.KfFields.domain_of_model_absent`).
Without inode 7 there is no gate child. -/
def ModelAbsentDomain : Prop :=
  ∀ {h s w}, Invariant installed h s w → MachineInv s →
    s.external.fileSystem.contents.get? 7 = none → ProcessDomain s.external none

namespace CutFiles

private theorem only_pid1 {k : KernelData} (domain : ProcessDomain k none) {tid : Tid} {t : Task}
    (found : k.task? tid = some t) : tid = pid1 := by
  have mem : tid ∈ k.tasks := by
    apply Std.TreeMap.mem_iff_isSome_getElem?.mpr
    change (k.task? tid).isSome = true
    simp [found]
  rcases domain.task tid mem with eq | eq
  · exact eq
  · cases eq

/-- At the cut PID 1 is in user mode, parked, pending `pause`, or blocked in `pause`. -/
theorem cut_phase {s : KernelState} (cut : Control.PauseGuardCut s) :
    ∃ t, s.external.task? pid1 = some t ∧ (t.phase = .user ∨ (∃ c, t.phase = .parked c) ∨
      (∃ entry, t.phase = .syscall entry ∧ Engine.syscallNumber entry.context = 34) ∨
      ∃ entry, t.phase = .blocked entry .pause) := by
  rcases cut with ⟨ctx, shown, _⟩ | ⟨t, entry, found, phase, nr⟩
  · obtain ⟨t, found, ph⟩ := scrub_phase shown
    rcases ph with user | parked
    · exact ⟨t, found, .inl user⟩
    · exact ⟨t, found, .inr (.inl ⟨ctx, parked⟩)⟩
  · rcases phase with pending | blocked
    · exact ⟨t, found, .inr (.inr (.inl ⟨entry, pending, nr⟩))⟩
    · exact ⟨t, found, .inr (.inr (.inr ⟨entry, blocked⟩))⟩

/-- PID 1 at the cut is neither exiting nor starting. -/
private theorem not_staged {s : KernelState} (cut : Control.PauseGuardCut s) {t : Task}
    (found : s.external.task? pid1 = some t) :
    (∀ work, t.phase ≠ .exiting work) ∧ (∀ ctx addr, t.phase ≠ .starting ctx addr) := by
  obtain ⟨t', found', phase⟩ := cut_phase cut
  cases Option.some.inj (found.symm.trans found')
  constructor <;> intros <;>
    rcases phase with p | ⟨_, p⟩ | ⟨_, p, _⟩ | ⟨_, p⟩ <;> rw [p] <;> simp

theorem reply_files {s u : KernelState} {answers es} (mi : MachineInv s)
    (domain : ProcessDomain s.external none) (cut : Control.PauseGuardCut s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    u.external.fileSystem = s.external.fileSystem := by
  cases KernelFrame.reply mi step with
  | @syscall tid call r pending ran done_ allowed kept ready noRestore init common fork openRows
      ordinaryStorage devices metadata writerSettings stored timers exec exitGroup after =>
    obtain ⟨_, was, cphase⟩ := pendingSyscall_lookup call
    have eq := only_pid1 domain was
    subst eq
    obtain ⟨t, found, phase⟩ := cut_phase cut
    cases Option.some.inj (was.symm.trans found)
    rcases phase with p | ⟨_, p⟩ | ⟨entry, p, nr⟩ | ⟨_, p⟩ <;> rw [p] at cphase <;> try cases cphase
    rw [nr] at ran
    obtain ⟨kernel, _⟩ := KernelFrame.pause_kernel call ran
    rw [after.files.filesystem, kernel]
    rfl
  | @exit tid task work r current found phase ran done_ stage release notify stored timers outcome
      after =>
    have eq := only_pid1 domain found
    subst eq
    exact ((not_staged cut found).1 work phase).elim
  | @start tid task ctx addr r current found phase ran done_ stores noStore started tasks groups
      stored timers rows =>
    have eq := only_pid1 domain found
    subst eq
    exact ((not_staged cut found).2 ctx addr phase).elim

theorem resume_rejected {s u : KernelState} {tid answers es} (mi : MachineInv s)
    (domain : ProcessDomain s.external none) (cut : Control.PauseGuardCut s)
    (step : Engine.step P s (.resume tid answers) = .next u es) : False := by
  obtain ⟨t', entry', wait, hf, hb, off⟩ := Files.resumed_blocked_task step
  have eq := only_pid1 domain hf
  subst eq
  obtain ⟨t, found, phase⟩ := cut_phase cut
  cases Option.some.inj (found.symm.trans hf)
  rcases phase with p | ⟨_, p⟩ | ⟨_, p, _⟩ | ⟨entry, p⟩
  · rw [p] at hb; cases hb
  · rw [p] at hb; cases hb
  · rw [p] at hb; cases hb
  · have quiet := mi.pid1.pid1Quiet.not_pending found
    rw [Cleanup.pid1_pause_reject_resume answers found p off quiet] at step
    contradiction

end CutFiles

open CutFiles in
/-- With no child and PID 1 at the cut, every accepted decision keeps the file system. -/
theorem files_of_cut {s d u es} (mi : MachineInv s) (domain : ProcessDomain s.external none)
    (cut : Control.PauseGuardCut s) (step : Engine.step P s d = .next u es) :
    u.external.fileSystem = s.external.fileSystem := by
  cases d with
  | run i => exact (KernelFrame.run mi step).files.filesystem
  | schedule tid => exact (KernelFrame.schedule mi step).files.filesystem
  | reply answers => exact reply_files mi domain cut step
  | resume tid answers => exact (resume_rejected mi domain cut step).elim
  | network id ev =>
    have view := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step)
    have fs := congrArg (fun k : KernelState => k.external.fileSystem) view
    change u.external.fileSystem = s.external.fileSystem at fs
    exact fs
  | trigger id answers =>
    rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
    contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    obtain ⟨_, facts⟩ := mi.procs
    rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
    contradiction

/-- `MachineCuts.terminalPause` at the target of every quiet accepted decision, over F1 (`waits`),
F2's absent case (`f2`), F3 and F4. -/
theorem terminalPause_of_cut {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (target : MachineInv u) (quiet : NoEmission h s d u es) (step : Engine.step P s d = .next u es)
    (waits : PauseWaits s) (f2 : ModelAbsentDomain) (sb : SwitchBounds)
    (aligned : Control.selected s → Pid1Phase.RetSuccessor s →
      ∃ f older, callStack h = f :: older ∧ stackPtr s = f.slot ∧ SlotSaved s f)
    (f3 : PauseSubGuard) (f4 : Pid1ChildPauseUnrun) :
    TerminalPauseContext u → TerminalPauseGuard installed (h ++ [Edge.mk s d u es]) u :=
  terminalPause_step inv mi target quiet step waits
    (fun cut missing => by rw [files_of_cut mi (f2 inv mi missing) cut step]; exact missing)
    sb aligned f3 f4

end ProvableZdr.Gate.Proof.Cut
