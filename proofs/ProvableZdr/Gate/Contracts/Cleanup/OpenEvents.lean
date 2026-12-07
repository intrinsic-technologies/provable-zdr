import ProvableZdr.Gate.Proof.Files.Dispatch

namespace ProvableZdr.Gate.Proof.Cleanup.OpenEvents
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- An accepted monadic computation leaves the syscall event list unchanged. -/
private def Keeps {α} (body : SysM α) := ∀ {ctx last v}, body.run ctx = .ok (v,last) → last.events = ctx.events

private theorem Keeps.bind {α β} {x : SysM α} {f : α → SysM β} (before : Keeps x)
    (after : ∀ v, Keeps (f v)) : Keeps (x >>= f) := by
  intro ctx last v ran
  rw [StateT.run_bind] at ran
  cases first : x.run ctx with
  | error stop => rw [first] at ran; contradiction
  | ok pair =>
    obtain ⟨val,mid⟩ := pair
    rw [first] at ran
    exact (after val ran).trans (before first)

private theorem Keeps.pure {α} (v : α) : Keeps (Pure.pure v) := by intro ctx last x eq; cases eq; rfl
private theorem Keeps.get : Keeps (MonadStateOf.get : SysM Context) := by intro ctx last x eq; cases eq; rfl
private theorem Keeps.refused {α} (e : Stop) : Keeps (throw e : SysM α) := by intro ctx last x eq; cases eq
private theorem Keeps.answer : Keeps readAnswer := by
  rintro ⟨k,a,es,fg,cpu⟩ last x eq; cases a <;> cases eq; rfl
private theorem Keeps.branch {α} {p : Prop} [Decidable p] {l r : SysM α} (a : Keeps l) (b : Keeps r) :
    Keeps (if p then l else r) := by split <;> assumption
private theorem Keeps.dependent {α} {p : Prop} [Decidable p] {l : p → SysM α} {r : ¬p → SysM α}
    (a : ∀ h, Keeps (l h)) (b : ∀ h, Keeps (r h)) : Keeps (dite p l r) := by split <;> first | apply a | apply b

local macro "packet_step" : tactic => `(tactic|
  (try dsimp only) <;> first
  | exact Keeps.answer
  | exact Keeps.get
  | apply Keeps.refused
  | apply Keeps.pure
  | apply Keeps.branch
  | refine Keeps.dependent (fun _ => ?_) (fun _ => ?_)
  | refine Keeps.bind ?_ (fun _ => ?_)
  | (split))

private theorem packet_tag : Keeps Open.FailurePacketTag.read := by
  unfold Open.FailurePacketTag.read
  repeat' packet_step

local macro "decodeTruncation" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.Choice.decodeTruncationFailure))
local macro "decodeLookup" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.Choice.decodeAfterLookup))

private theorem truncation_packet (k rs req reservation path prepared id md lookup err st) :
    Keeps (decodeTruncation k rs req reservation path prepared id md lookup err st) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.Choice.decodeTruncationFailure))))
  repeat' packet_step

set_option maxHeartbeats 2400000 in
private theorem lookup_packet (k rs req reservation path prepared failure) :
    Keeps (decodeLookup k rs req reservation path prepared failure) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.Choice.decodeAfterLookup))))
  repeat' first | apply truncation_packet | packet_step

set_option maxHeartbeats 2400000 in
private theorem choice (k rs req) : Keeps (Open.Choice.read k rs req) := by
  unfold Open.Choice.read
  repeat' first | apply lookup_packet | exact packet_tag | packet_step


/-- Completing an open-choice packet reads answers without emitting events. -/
theorem choice_events {k rs req ctx last v}
    (ran : (Open.Choice.read k rs req).run ctx = .ok (v,last)) : last.events = ctx.events := choice _ _ _ ran

private theorem Keeps.loop {α β} (xs : List α) (init : β) (f : α → β → SysM (ForInStep β))
    (body : ∀ a b, Keeps (f a b)) : Keeps (forIn xs init f) := by
  induction xs generalizing init with
  | nil => simp only [List.forIn_nil]; exact Keeps.pure _
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Keeps.bind (body _ _)
    intro res
    cases res with
    | done => exact Keeps.pure _
    | yield b => exact ih b

theorem driver_events {ctx last : Context} {space} (ran : (Driver.releaseUnheld space).run ctx = .ok ((),last)) :
    last.events = ctx.events := by
  suffices frame : Keeps (Driver.releaseUnheld space) from frame ran
  unfold Driver.releaseUnheld Kvm.releaseUnheld
  refine Keeps.bind Keeps.get (fun _ => ?_)
  refine Keeps.bind (Keeps.loop _ _ _ (fun _ _ => ?_)) (fun _ => ?_)
  · unfold Kvm.ApicSlotDeletion.read readSucceedsOr
    repeat' packet_step
  · intro ctx last x eq; cases eq; rfl

/-- Recover the catalog handler's outcome and its event list. The driver sweep on a
return may consume answers, but preserves that list. Blocking skips the sweep. -/
theorem dispatch_outcome_release {k nr raw answers cpu r body}
    (route : catalog.lookup nr = some body)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) :
    ∃ last, (body raw).run ⟨k,answers,[],none,cpu⟩ = .ok (r.outcome,last) ∧ r.events = last.events ∧
      r.kernel.tasks = last.kernel.tasks ∧ (LinuxUserProofs.VM.NoKvm last.kernel → r.kernel = last.kernel) := by
  unfold Syscalls.execute at ran
  rw [route] at ran
  unfold runOutcome at ran
  dsimp only [bind,Except.bind] at ran
  split at ran <;> try contradiction
  rename_i pair run
  obtain ⟨out,after⟩ := pair
  split at ran <;> try contradiction
  cases ran
  unfold withDriverReleaseOnReturn at run
  obtain ⟨value,mid,handler,finish⟩ := Files.sysm_bind_ok run
  cases value <;> dsimp only at finish <;> try (cases finish; exact ⟨_,handler,rfl,rfl,fun _ => rfl⟩)
  obtain ⟨task,next,getTask,sweep⟩ := Files.sysm_bind_ok finish
  obtain ⟨⟨⟩,last,release,done_⟩ := Files.sysm_bind_ok sweep
  cases done_
  have same : next = mid := by
    unfold getCurrentTask at getTask
    rw [StateT.run_bind,StateT.run_get,pure_bind] at getTask
    split at getTask <;> cases getTask
    rfl
  subst next
  refine ⟨_,handler,driver_events release,Files.driver_tasks release,?_⟩
  intro noKvm
  have skip := LinuxUserProofs.VM.releaseUnheld_run_of_allKvmReferenced task.space mid noKvm.allKvmReferenced
  change Kvm.releaseUnheld task.space mid = _ at release
  rw [skip] at release
  cases release
  rfl

theorem dispatch_outcome_frame {k nr raw answers cpu r body}
    (route : catalog.lookup nr = some body)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) :
    ∃ last, (body raw).run ⟨k,answers,[],none,cpu⟩ = .ok (r.outcome,last) ∧ r.events = last.events ∧
      r.kernel.tasks = last.kernel.tasks := by
  obtain ⟨last,handler,events,tasks,_⟩ := dispatch_outcome_release route ran
  exact ⟨last,handler,events,tasks⟩

theorem dispatch_outcome_events {k nr raw answers cpu r body}
    (route : catalog.lookup nr = some body)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) :
    ∃ last, (body raw).run ⟨k,answers,[],none,cpu⟩ = .ok (r.outcome,last) ∧ r.events = last.events := by
  obtain ⟨last,handler,events,_⟩ := dispatch_outcome_frame route ran
  exact ⟨last,handler,events⟩

end ProvableZdr.Gate.Proof.Cleanup.OpenEvents
