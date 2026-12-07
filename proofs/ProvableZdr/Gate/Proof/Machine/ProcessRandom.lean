import ProvableZdr.Gate.Proof.Machine.ProcessHandlers

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls
open Files.WriteActions.KernelKeeps

private theorem random_effect {S : KernelData → Prop} {k : KernelData} {args bs result}
    (copy : ∀ {k u addr bytes}, S k → KernelData.copyToUser k addr bytes = some u → S u)
    (mark : ∀ {k}, S k → S {k with randomReady := true}) (h : S k)
    (ran : Getrandom.complete k args bs = some result) : S result.kernel := by
  let u : KernelData := if !args.has Getrandom.GRND_INSECURE then {k with randomReady := true} else k
  have ready : S u := by unfold u; split <;> first | exact mark h | exact h
  unfold Getrandom.complete at ran
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at ran
  obtain ⟨_, _, rest⟩ := ran
  split at rest <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at rest
  · obtain ⟨_, _, rfl⟩ := rest
    exact ready
  · obtain ⟨next, copied, rfl⟩ := rest
    exact copy ready copied

local macro "rand_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact getState
  | with_reducible exact answer
  | with_reducible apply ret
  | with_reducible apply stop
  | with_reducible apply branch
  | with_reducible refine seq ?_ (fun _ => ?_)
  | split)

/-- `List.mapM` of steps that keep the property keeps it. -/
private theorem keeps_mapM {S : KernelData → Prop} {α β} (f : α → SysM β)
    (each : ∀ a, Files.WriteActions.KernelKeeps S (f a)) :
    ∀ l : List α, Files.WriteActions.KernelKeeps S (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact ret _
  | a :: l => by
    rw [List.mapM_cons]
    exact seq (each a) (fun _ => seq (keeps_mapM f each l) (fun _ => ret _))

/-- lean-x86: `readBytes` takes its answers with `readAnswers`, then maps them with
`List.mapM`. -/
private theorem random_bytes {S : KernelData → Prop} (count : Nat) : Files.WriteActions.KernelKeeps S
    ((privconst% LinuxUser.Syscalls.Getrandom LinuxUser.Syscalls.Getrandom.readBytes) count) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Getrandom `LinuxUser.Syscalls.Getrandom.readBytes))))
  with_reducible refine seq ?_ ?_
  · unfold readAnswers
    with_reducible refine action_inspect _ ?_
    intro c saved
    try dsimp +zetaHave only
    repeat' first
      | (rintro _ _ _ _ ⟨⟩; exact saved)
      | rand_step
  · intro items
    with_reducible refine keeps_mapM _ ?_ items
    intro answer
    try dsimp +zetaHave only
    repeat' rand_step

/-- lean-x86: getrandom reads its reply with `Choice.read` (an error, or a count). -/
private theorem random_choice {S : KernelData → Prop} (ready args) :
    Files.WriteActions.KernelKeeps S (Getrandom.Choice.read ready args) := by
  unfold Getrandom.Choice.read
  repeat' rand_step

theorem random_body_preserves_copy {S : KernelData → Prop}
    (copy : ∀ {k u addr bytes}, S k → KernelData.copyToUser k addr bytes = some u → S u)
    (mark : ∀ {k}, S k → S {k with randomReady := true}) (args : Getrandom.Arguments) :
    Files.WriteActions.KernelKeeps S (Getrandom.execute args) := by
  unfold Getrandom.execute
  repeat' first
    | (with_reducible apply effect; exact random_effect copy mark (by assumption) (by assumption))
    | ((try dsimp only) <;> first
      | with_reducible exact action_read Walk.Reads.space
      | with_reducible exact action_read (Walk.Reads.fault ..)
      | with_reducible apply random_bytes
      | with_reducible apply random_choice
      | with_reducible apply access
      | with_reducible refine action_inspect _ (fun _ saved => ?_)
      | with_reducible exact answer
      | with_reducible apply ret
      | with_reducible apply stop
      | with_reducible apply branch
      | with_reducible refine seq ?_ (fun _ => ?_)
      | split)

theorem random_body_preserves {S : KernelData → Prop}
    (memory : ∀ {k u}, S k → MemoryFrame k u → S u)
    (mark : ∀ {k}, S k → S {k with randomReady := true}) (args : Getrandom.Arguments) :
    Files.WriteActions.KernelKeeps S (Getrandom.execute args) :=
  random_body_preserves_copy (fun h copied => memory h (.copy copied)) mark args

/-- Process and resource rows across getrandom's readiness update, short copy, and return. -/
theorem random_completed {s u : KernelState} {tid raw answers r es child}
    (mi : MachineInv s) (old : Facts s.external child)
    (ran : Syscalls.execute s.external 318 raw answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child := by
  apply HandlerResult.complete _ done_
  exact Handles.dispatch (handler := Handler.returning fun raw => growingStacks (Getrandom.execute
    (Getrandom.Arguments.decode raw))) (.of_machine mi old) rfl (Handles.returning (StateAction.growing (random_body_preserves HandlerState.memory (fun h => by
      obtain ⟨f, free, ready, nil⟩ := h
      exact ⟨⟨f.domain.of_domains (fun _ m => m) (fun _ m => m), f.tasks, f.groups, f.fork.of_tables rfl rfl rfl,
        f.parents.of_processes rfl, f.leaders.of_tables rfl, f.noNotification, f.initParent.of_processes rfl,
        f.waits.of_tasks rfl⟩, ⟨free.files, free.vms⟩, ⟨ready.root, ready.init, ready.actions⟩, nil⟩) _))) ran

end ProvableZdr.Gate.Proof.Procs
