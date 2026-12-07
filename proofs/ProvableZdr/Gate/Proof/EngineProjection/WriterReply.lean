import ProvableZdr.Gate.Proof.EngineProjection.Writer
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

private theorem writer_syscall {h s w u es answers actor r}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (call : KernelData.PendingSyscall s.external actor) (pending : s.external.pendingSyscall? actor = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (after_ : KernelFrame.Completion r.kernel u.external)
    (targets : PipeTargets s.external r.kernel) : WriterAt s u := by
  intro tid n p t v image image' _ _ found alive small old
  obtain ⟨m, was, keep⟩ := after_.child.tasks tid v found
  obtain ⟨prior, was', queue⟩ := after_.rows.queues.tasks tid v found
  cases Option.some.inj (was.symm.trans was')
  have midImage : childExecutable {s with external := r.kernel} tid = some 4 :=
    (childExecutable_of_task (s := {s with external := r.kernel}) (u := u)
      after_.child.exe found was keep.1).symm.trans image'.2
  have live : ∀ work, m.phase ≠ .exiting work := by
    intro work eq
    have active := (queue alive).1
    simp [Task.exitWork, eq] at active
  refine writer_tables (s := {s with external := r.kernel}) was found keep.2.1
    after_.rows.tables after_.rows.opened ?_
  rcases KernelFrame.engine_descriptor_handler inv mi step call rfl pending ran tid m image.1 was live midImage with
    ⟨_, entries⟩ | ⟨⟨rfl, exec⟩, _⟩
  · exact writer_of_entries (entries n (List.mem_cons_of_mem 0 small)) targets old
  · have allowed := (mi.childCalls.engine.pending tid image.1 call image.2).1.allowed
    rw [exec] at allowed
    exact absurd allowed (by decide)

/-- Only the raw syscall handler can change a live engine's output description. -/
theorem writer_reply_of_targets {h s w u es answers} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (targets : ∀ {actor r} (call : KernelData.PendingSyscall s.external actor),
      s.external.pendingSyscall? actor = some call →
      Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
      Engine.completeSyscall P s actor r = .next u es → PipeTargets s.external r.kernel) : WriterAt s u := by
  have mi := src.machine
  cases KernelFrame.reply mi step with
  | syscall call r pending ran done_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ after_ =>
    intro tid n p t v
    apply writer_syscall inv mi step call pending ran after_ (targets call pending ran done_) (tid := tid) (n := n) (p := p) (t := t) (v := v)
  | @exit actor task work _ _ hit phase _ _ _ _ _ _ _ _ _ =>
    intro tid n p t v image _ before live
    obtain ⟨index,facts⟩ := mi.procs
    have other : actor ≠ pid1 := by
      rintro rfl
      obtain ⟨init,atInit,_,alive,_⟩ := mi.pid1.pid1Process.task
      cases Option.some.inj (hit.symm.trans atInit)
      simp [Task.exitWork, phase] at alive
    have childId {i : Tid} {a : Task} (off : i ≠ pid1) (row : s.external.task? i = some a) :
        some i = index :=
      (facts.domain.task i (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row))).resolve_left off
    have same := Option.some.inj ((childId image.1 before).trans (childId other hit).symm)
    subst actor
    cases Option.some.inj (hit.symm.trans before)
    simp [Task.exitWork, phase] at live
  | @start actor task ctx addr _ _ hit phase _ _ _ _ _ _ =>
    exact (src.extra.prefixRest.noStarting actor task ctx addr hit phase).elim

end ProvableZdr.Gate.Proof.EngineProjectionCases
