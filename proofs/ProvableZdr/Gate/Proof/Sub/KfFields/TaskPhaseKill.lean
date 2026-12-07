import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhaseOrdinary

namespace ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Walk Sub.ChildExecPath
open Files.WriteActions (KernelKeeps)
namespace KillPhases

private abbrev Good (id : Tid) (k : KernelData) := Peers id k ∧ Files.DeliveryReady k

private theorem inspect {id α} {f : Context → SysM α}
    (next : ∀ c, Good id c.kernel → KernelKeeps (Good id) (f c)) : KernelKeeps (Good id) (get >>= f) := by
  intro c last v h ran
  exact next c h h (Transfers.run_get_bind ran)

private theorem set {id k} (h : Good id k) : KernelKeeps (Good id) (setKernel k) := by
  rintro _ _ _ _ ⟨⟩; exact h

private theorem wake {id k} (h : Good id k) (pid t sig) :
    Good id (k.wakeForSignal pid t sig).1 := by
  refine ⟨?_,(Handled.wake k pid t sig).ready h.2⟩
  have flag (u : KernelData) (x : Tid) (prev : Peers id u) :
      Peers id (u.modifyTask x fun row => {row with sharedSignalWake := true}) :=
    prev.phaseFrame (.modify _ _ _ (fun _ _ => rfl))
  unfold KernelData.wakeForSignal
  dsimp only
  split <;> try exact h.1
  split
  · exact flag _ _ h.1
  · split <;> try exact h.1
    exact flag _ _ (h.1.phaseFrame (.tables rfl))

private theorem edit {id k} (h : Good id k) (pid) (f : Process → Process)
    (actions : ∀ p, (f p).signalActions = p.signalActions) : Good id (k.modifyProcess pid f) :=
  ⟨h.1.phaseFrame (.tables rfl), (Handled.modifyProcess k pid f actions).ready h.2⟩

private theorem queued {id} (c : Context) (prior : Good id c.kernel) (pid t sig) (queue : List Signal.Info) :
    KernelKeeps (Good id) (setKernel ((c.kernel.wakeForSignal pid t sig).1.modifyProcess pid
      fun p => {p with sharedPending := queue})) :=
  set (edit (wake prior pid t sig) _ (fun p => {p with sharedPending := queue}) (fun _ => rfl))

private theorem discard {id} (pid sig) : KernelKeeps (Good id) (SendSignal.discardInitStop pid sig) := by
  intro c last v h ran
  refine ⟨?_, (Handlers.discardStop pid sig ran).ready h.2⟩
  unfold SendSignal.discardInitStop at ran
  split at ran
  · cases ran; exact h.1
  · have ran := Transfers.run_get_bind ran
    dsimp only at ran
    split at ran
    · cases ran; exact h.1
    · obtain ⟨_,_,changed,last⟩ := run_bind_ok ran
      cases changed; cases last
      intro q away t row
      change ((c.kernel.tasks.map _)[q]?) = some t at row
      rw [Std.TreeMap.getElem?_map] at row
      obtain ⟨a,found,eq⟩ := Option.map_eq_some_iff.mp row
      have inactive := h.1 q away a found
      split at eq <;> cases eq <;> exact inactive

private theorem fatal {id} (pid sig) : KernelKeeps (Good id) (SendSignal.killCaller pid sig) := by
  intro c last v h ran
  change (Exit.fatal pid _).run c = _ at ran
  refine ⟨?_, (Handled.fatal h.2 ran).1.ready h.2⟩
  by_cases same : pid = .namespaceInit
  · rw [same] at ran
    unfold Exit.fatal at ran
    simp only [StateT.run_bind,StateT.run_get,pure_bind,Files.check_init_exit_eq,h.2.root] at ran
    contradiction
  have ok : pid.requireNotGlobalInit c.kernel.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit,same]
  obtain ⟨init, hit, group⟩ := Option.map_eq_some_iff.mp h.2.init
  cases hp : c.kernel.process? pid with
  | none =>
    unfold Exit.fatal at ran
    simp only [StateT.run_bind, StateT.run_get,pure_bind,Files.check_init_exit_eq,ok,liftRequire,
      StateT.run_pure,Files.commit_group_eq,hp] at ran
    contradiction
  | some p =>
    rw [fatal_run_with_peer _ hp (Procs.fatal_has_peer hit group same) ok] at ran
    cases ran
    exact h.1.phaseFrame (.groupExit _ _ _ _ _)

local macro "kill_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact KernelKeeps.task
  | with_reducible exact KernelKeeps.answer
  | with_reducible apply KernelKeeps.required
  | with_reducible apply KernelKeeps.succeeds
  | with_reducible apply KernelKeeps.ret
  | with_reducible apply KernelKeeps.stop
  | with_reducible apply KernelKeeps.branch
  | with_reducible refine inspect (fun c held => ?_)
  | with_reducible refine KernelKeeps.seq ?_ (fun _ => ?_)
  | split)

set_option maxHeartbeats 3000000 in
private theorem raw {id} (args : RawArguments) : KernelKeeps (Good id) (Kill.execute args) := by
  have act (p s) : KernelKeeps (Good id) (SendSignal.action p s) := by unfold SendSignal.action; repeat' kill_step
  have ign (k p b a s) : KernelKeeps (Good id) (SendSignal.ignored k p b a s) := by unfold SendSignal.ignored; repeat' kill_step
  have entry (t p g u s c) : KernelKeeps (Good id) (SendSignal.queueEntry t p g u s c) := by
    unfold SendSignal.queueEntry
    repeat' first
      | (unfold SendSignal.QueueAllocation.read)
      | kill_step
  -- lean-x86: kill's external-PID answer is read by `Kill.ExternalChoice.read?`.
  have ext (sig known capable) : KernelKeeps (Good id) (Kill.ExternalChoice.read? sig known capable) := by
    unfold Kill.ExternalChoice.read?
    repeat' first
      | with_reducible exact KernelKeeps.peek
      | (with_reducible apply KernelKeeps.discarded; exact KernelKeeps.answer)
      | kill_step
  unfold Kill.execute
  repeat' first
    | (with_reducible apply queued; assumption)
    | (change KernelKeeps _ (modifyKernel _); rintro _ _ _ prior ⟨⟩; exact edit prior _ _ (fun _ => rfl))
    | with_reducible apply fatal
    | with_reducible apply discard
    | with_reducible apply act
    | with_reducible apply ign
    | with_reducible apply entry
    | with_reducible apply ext
    | kill_step

theorem dispatch {s : KernelState} {tid answers r} (mi : MachineInv s) (peers : Peers tid s.external)
    (call : KernelData.PendingSyscall s.external tid) (number : Engine.syscallNumber call.entry.context = 62)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : Peers tid r.kernel := by
  rw [number] at ran
  exact (dispatch_rel (R := Peers tid) (handler := Kill.execute) (post := fun _ => True) rfl
    (fun body => ⟨(raw _ ⟨peers,(Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)⟩ body).1,trivial⟩)
    (fun prior quiet => prior.phaseFrame (.tables quiet.tasks)) ran).1

end KillPhases
end ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
