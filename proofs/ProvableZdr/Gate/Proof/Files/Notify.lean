import ProvableZdr.Gate.Proof.Files.UserCopy

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls

/-- Ignore the bookkeeping that wakes a parent, retires a PID and publishes
the exit event. Every file reference and socket record stays observable. -/
private def resourceView (k : KernelData) : KernelData :=
  { k with tasks := {}, processes := {}, current := none, notifyingChild := none,
           time.observations := {} }

private theorem wake_resources (k : KernelData) (pid : ProcessId) (t : Tid) (signal : Nat) :
    resourceView (k.wakeForSignal pid t signal).1 = resourceView k := by
  unfold KernelData.wakeForSignal
  dsimp only [Id.run, pure, bind]
  split <;> first | rfl | skip
  split <;> first | rfl | skip
  split <;> rfl

private theorem queued_resources {k next : KernelData} {pid a answers remaining}
    (queued : k.queueParentNotification pid a answers = some (next, remaining)) :
    resourceView next = resourceView k := by
  unfold KernelData.queueParentNotification at queued
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at queued
  obtain ⟨child, _, status, _, owner, _, task, _, parent, _, leader, _, packet⟩ := queued
  have done (info : Signal.Info) (dumped : Option Bool) (rest : List Answer) :
      let w := (k.wakeForSignal task.process owner Signal.SIGCHLD).1
      let p := w.modifyProcess task.process fun g => {g with sharedPending := g.sharedPending ++ [info]}
      let n := p.modifyProcess pid fun g => {g with coreDumped := dumped}
      (if (parent.action Signal.SIGCHLD).flags &&& Signal.SA_NOCLDWAIT != 0 then n.reapProcess pid else n, rest) =
        (next, remaining) → resourceView next = resourceView k := by
    dsimp only
    intro eq
    have first := congrArg Prod.fst eq
    dsimp only at first
    split at first <;> rw [← first] <;> exact wake_resources ..
  split at packet <;> try simp only [Option.bind_some, Option.some.injEq] at packet
  all_goals first | exact done _ _ _ packet | contradiction | skip
  obtain ⟨_, _, report⟩ := Option.bind_eq_some_iff.mp packet
  split at report <;> first | exact done _ _ _ (Option.some.inj report) | skip
  split at report <;> first | exact done _ _ _ (Option.some.inj report) | contradiction

private theorem notify_resources {k next : KernelData} {answers events}
    (observed : k.notifyParent answers = some (next, events)) :
    resourceView next = resourceView k := by
  unfold KernelData.notifyParent at observed
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at observed
  obtain ⟨pid, _, status, _, packet⟩ := observed
  cases answers with
  | nil => cases packet
  | cons answer rest =>
    simp only [Option.bind_eq_some_iff] at packet
    obtain ⟨allocated, _, ⟨after, tail⟩, queued, eq⟩ := packet
    cases tail with
    | nil =>
      have states := congrArg Prod.fst (Option.some.inj eq)
      exact (congrArg resourceView states.symm).trans (queued_resources (next := after) queued)
    | cons => cases eq

end ProvableZdr.Gate.Proof.Files
