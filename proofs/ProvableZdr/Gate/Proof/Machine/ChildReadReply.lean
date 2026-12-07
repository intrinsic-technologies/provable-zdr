import ProvableZdr.Gate.Proof.Machine.ChildReadHandler
import ProvableZdr.Gate.Contracts.Coverage.ReplyWalk

namespace ProvableZdr.Gate.Proof.ChildFds
open Spec Spec.Gate LinuxUser LinuxUserProofs Walk

/-- A result that is a gap on both arms of a condition is no next state. -/
private theorem gap_ite_next {c : Prop} [Decidable c] {a b u es}
    (step : (if c then Step.Result.gap a else Step.Result.gap b) = .next u es) : False := by
  split at step <;> cases step

/-- On a successful scalar return, the caller goes into user mode. Signal delivery can
terminate it, but cannot install a new blocked entry for it. -/
private theorem returned_caller {s u : KernelState} {tid es v} {r : Syscalls.Result}
    (ready : Files.DeliveryReady r.kernel) (out : r.outcome = .returns v)
    (step : Engine.completeSyscall P s tid r = .next u es)
    {t e w} (row : u.external.task? tid = some t) (phase : t.phase = .blocked e w) : False := by
  simp only [Engine.completeSyscall, out, Rseq.guardTransition] at step
  split at step <;> try contradiction
  split at step
  · exact gap_ite_next step
  cases pending : r.kernel.pendingSyscall? tid with
  | none => simp [pending] at step
  | some call =>
    simp only [pending] at step
    have live := (privconst% ProvableZdr.Gate.Contracts.Coverage.ReplyWalk
      ProvableZdr.Gate.Proof.Coverage.resumed_ready) (s := s) ready call (Engine.returnFromSyscall call.entry v)
    obtain ⟨old, was, kept⟩ := (ChildKept.default_delivery live step).tasks tid t row
    change (r.kernel.setTask tid {call.task with phase := .user}).task? tid = some old at was
    rw [task?_setTask, ite_eq_left rfl] at was
    cases was
    rcases kept.2.2.2.1 e (.inl ⟨w, phase⟩) with ⟨_, eq⟩ | ⟨_, eq⟩ <;> cases eq

/-- A child handler which preserves task identities can only leave a blocked engine read on
the calling child. Its saved entry identifies the read, even when the handler initially had
no read-specific assumptions. -/
theorem readWaits_child_handler {s u : KernelState} {tid answers r es} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (handled : Handled s.external r.kernel) (normal : NoRestore r.outcome)
    (step : Engine.completeSyscall P s tid r = .next u es) : BlockedReadPipe u := by
  intro id t e w other engine row phase number
  have ready := handled.ready (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
  have finish := ChildKept.complete ready normal.1 step
  obtain ⟨m, mid, side⟩ := finish.tasks id t row
  obtain ⟨b, before, space, _, _, origin, _⟩ := handled.replied.tasks id m mid
  obtain ⟨_, caller, pending⟩ := pendingSyscall_lookup call
  obtain ⟨index, facts⟩ := mi.procs
  have member {q t} (got : s.external.task? q = some t) : q ∈ s.external.tasks :=
    Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some got)
  have same : id = tid := Option.some.inj
    (((facts.domain.task id (member before)).resolve_left other).trans
      ((facts.domain.task tid (member caller)).resolve_left child).symm)
  subst id
  cases Option.some.inj (caller.symm.trans before)
  have saved : call.entry = e := by
    rcases origin e (side.2.2.2.1 e (.inl ⟨w, phase⟩)) with (⟨_, eq⟩ | ⟨_, eq⟩) | ⟨eq, _⟩ <;>
      rw [pending] at eq <;> cases eq
    rfl
  subst e
  have exe := childExecutable_of_task (s := s) (u := u)
    (fun q => (finish.exe q).trans (handled.replied.exe q)) row caller (side.1.trans space)
  cases out : r.outcome with
  | returns v => exact (returned_caller ready out step row phase).elim
  | exits =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    rename_i allowed
    cases step
    simp [row, Task.exitWork, phase] at allowed
  | restores ctx fp => exact (normal.1 _ _ out).elim
  | executes pc sp => exact (normal.2 _ _ out).elim
  | blocked =>
    have read : Engine.syscallNumber call.entry.context = 0 ∨ Engine.syscallNumber call.entry.context = 19 :=
      number.imp (fun n => BitVec.eq_of_toNat_eq n) (fun n => BitVec.eq_of_toNat_eq n)
    exact readWaits_complete_blocked (engine_read_blocked mi call child (exe.symm.trans engine) read ran out)
      out step other engine row phase number

end ProvableZdr.Gate.Proof.ChildFds
