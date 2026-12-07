import ProvableZdr.Gate.Proof.Files.FatalFrame

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls

/-- Fatal delivery cannot finish global init. Every other process has the
init task in the kernel's task table. -/
theorem fatal_with_init {ctx last : Context} {pid status value}
    (root : ctx.kernel.hostFacts.nestedPidNamespace = .known false)
    (init : ∃ t, ctx.kernel.task? pid1 = some t ∧ t.process = .namespaceInit)
    (ran : (Exit.fatal pid status).run ctx = .ok (value,last)) : CopyFrame ctx.kernel last.kernel := by
  by_cases same : pid = .namespaceInit
  · subst pid
    unfold Exit.fatal at ran
    simp only [StateT.run_bind,StateT.run_get,pure_bind] at ran
    rw [check_init_exit_eq] at ran
    simp only [root] at ran
    contradiction
  · obtain ⟨task,found,process⟩ := init
    exact fatal_with_peer found (fun eq => same (eq.symm.trans process)) ran

expose_eqn LinuxUser.Engine LinuxUser.Engine.killProcessStep as fatal_delivery_eq

/-- A real fatal step preserves the filesystem and socket table whether or not
trap delivery first clears the process's unkillable flag. -/
theorem fatal_delivery_frame {s u : KernelState} {pid status es emitted forced}
    (root : s.external.hostFacts.nestedPidNamespace = .known false)
    (init : ∃ t, s.external.task? pid1 = some t ∧ t.process = .namespaceInit)
    (step : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status es forced = .next u emitted) :
    CopyFrame s.external u.external := by
  let k := if forced then s.external.clearUnkillable pid else s.external
  have facts : CopyFrame s.external k ∧ k.hostFacts = s.external.hostFacts ∧
      k.tasks = s.external.tasks := by
    unfold k KernelData.clearUnkillable
    repeat' first
      | exact ⟨⟨rfl,rfl,fun old => ⟨old.tree,old.cwd,old.opened,old.spaces,old.execs⟩⟩,
          rfl,rfl⟩
      | split
  have root' : k.hostFacts.nestedPidNamespace = .known false := by rw [facts.2.1]; exact root
  have init' : ∃ t, k.task? pid1 = some t ∧ t.process = .namespaceInit := by
    simpa only [KernelData.task?,facts.2.2] using init
  rw [fatal_delivery_eq] at step
  change (match runOutcome k [] (Exit.fatal pid status) with
    | .ok r => Step.Result.next {s with external := r.kernel} (es ++ r.events)
    | .error stop => Step.Result.ofStop .unsupportedForm stop) = .next u emitted at step
  cases result : runOutcome k [] (Exit.fatal pid status) with
  | error stop => rw [result] at step; cases stop <;> contradiction
  | ok r =>
    rw [result] at step
    cases step
    unfold runOutcome at result
    dsimp only [bind,Except.bind] at result
    split at result <;> try contradiction
    rename_i pair executed
    obtain ⟨value,last⟩ := pair
    split at result <;> try contradiction
    cases result
    exact facts.1.trans (fatal_with_init root' init' executed)

/-- A completed default trap on a kernel with its global init still present
can only queue fatal exit work. -/
theorem trapped_default_frame {s u : KernelState} {p t trap failing events}
    (ref : KernelData.TaskAt s.external t)
    (root : s.external.hostFacts.nestedPidNamespace = .known false)
    (init : ∃ task, s.external.task? pid1 = some task ∧ task.process = .namespaceInit)
    (defaulted : ∀ proc, s.external.process? ref.task.process = some proc →
      ∀ signal, Engine.forcedHandler proc ref.task signal = none)
    (step : Engine.trapped p s ref trap failing = .next u events) : CopyFrame s.external u.external := by
  unfold Engine.trapped at step
  dsimp only [Id.run,bind,pure] at step
  split at step <;> try contradiction
  rename_i proc present
  split at step <;> try contradiction
  split at step <;> try contradiction
  rename_i signal chosen
  rw [defaulted proc present signal] at step
  exact fatal_delivery_frame root init step

end ProvableZdr.Gate.Proof.Files
