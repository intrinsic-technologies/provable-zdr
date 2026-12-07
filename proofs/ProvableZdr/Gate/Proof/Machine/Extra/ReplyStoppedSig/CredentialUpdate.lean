import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.CredentialKnown

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

/-- Copy of the private `knownIds_fix` in `CredentialKnown`. -/
private theorem knownIds_fix' (old new : Credentials) (b : KnownIds new) :
    KnownIds (old.fixSetuid new) := by
  unfold Credentials.fixSetuid
  dsimp only [Id.run]
  split
  · exact b
  · repeat' split
    all_goals constructor <;> (try dsimp [Capabilities.replaceEffective,Capabilities.empty,Capabilities.ofMask]) <;> first | exact b.uid | exact b.gid | exact b.permittedUid | exact b.permittedGid | exact b.saved | rfl

/-- `KnownIds.install` at every process-limit flag (lean-x86 gives `install` the flag). -/
private theorem knownIds_install {c} (known : KnownIds c) (args : Setresid.Arguments) (kind : Setresid.Kind)
    (flag) : KnownIds (args.install kind c flag) := by
  cases kind <;> simp only [Setresid.Arguments.install] <;> split <;> try exact known
  · apply knownIds_fix' _ _
    exact ⟨known.saved,known.uid,known.gid,known.permittedUid,known.permittedGid⟩
  · refine ⟨?_,known.uid,known.gid,known.permittedUid,known.permittedGid⟩
    cases args.saved <;> simp [known.saved]

/-- A `setresuid`/`setresgid` step from kernel `k`: it keeps `k`, or installs `a.install kind` of the
caller's credentials, at some process-limit flag, into the caller `tid`. -/
private def SetresEnd (k : KernelData) (tid : Tid) (task : Task) (a : Setresid.Arguments)
    (kind : Setresid.Kind) {α : Type} (op : SysM α) : Prop :=
  ∀ {d : Context} {v : α} {l : Context}, d.kernel = k → op.run d = .ok (v,l) →
    l.kernel = k ∨ ∃ flag, l.kernel = k.setTask tid {task with credentials := a.install kind task.credentials flag}

namespace SetresEnd
variable {k : KernelData} {tid : Tid} {task : Task} {a : Setresid.Arguments} {kind : Setresid.Kind}

private theorem reads {α : Type} {op : SysM α} (r : Walk.Reads op) : SetresEnd k tid task a kind op := by
  intro d v l same ran
  exact .inl ((r ran).trans same)

private theorem ret {α : Type} (x : α) : SetresEnd k tid task a kind (pure x : SysM α) :=
  reads (Walk.Reads.ret x)

private theorem stop {α : Type} (e : Stop) : SetresEnd k tid task a kind (throw e : SysM α) :=
  reads (Walk.Reads.stop e)

private theorem bind {α β : Type} {op : SysM α} {f : α → SysM β} (r : Walk.Reads op)
    (rest : ∀ x, SetresEnd k tid task a kind (f x)) : SetresEnd k tid task a kind (op >>= f) := by
  intro d v l same ran
  obtain ⟨x, mid, first, tail⟩ := run_bind_ok ran
  exact rest x ((r first).trans same) tail

private theorem branch {α : Type} (c : Prop) [Decidable c] {yes no : SysM α}
    (left : SetresEnd k tid task a kind yes) (right : SetresEnd k tid task a kind no) :
    SetresEnd k tid task a kind (if c then yes else no) := by
  split
  · exact left
  · exact right

/-- Every read of the caller's task gives `task`. -/
private theorem current {β : Type} (caller : k.currentTask? = some task) {f : Task → SysM β}
    (rest : SetresEnd k tid task a kind (f task)) : SetresEnd k tid task a kind (getCurrentTask >>= f) := by
  intro d v l same ran
  obtain ⟨t, mid, read, tail⟩ := run_bind_ok ran
  obtain ⟨rfl, got⟩ := run_getCurrentTask read
  rw [same] at got
  cases Option.some.inj (caller.symm.trans got)
  exact rest same tail

private theorem install {β : Type} (selected : k.current = some tid) (found : k.task? tid = some task)
    (flag) {g : Unit → SysM β} (rest : ∀ x, Walk.Reads (g x)) :
    SetresEnd k tid task a kind
      (modifyCurrentTask (fun t => {t with credentials := a.install kind task.credentials flag}) >>= g) := by
  intro d v l same ran
  obtain ⟨u, mid, set_, tail⟩ := run_bind_ok ran
  obtain ⟨x, t, at_, got, done_⟩ := Contracts.Attempt.modifyCurrentTask_run set_
  rw [same] at at_ got done_
  cases Option.some.inj (selected.symm.trans at_)
  cases Option.some.inj (found.symm.trans got)
  exact .inr ⟨flag, ((rest u) tail).trans done_⟩

end SetresEnd

private theorem reads_process : Walk.Reads getProcess := by unfold getProcess; repeat' reads_step
private theorem reads_current : Walk.Reads getCurrent := by unfold getCurrent; repeat' reads_step
private theorem reads_require {α : Type} (r : Recorded α) (fact) : Walk.Reads (r.require fact) := by
  unfold Recorded.require liftRequire; repeat' reads_step

/- Strengthens CrossTask.setresidKernel with the credential installation.
lean-x86: `install` takes the process-limit flag (`Setresid.limitFlag`) of the new real user. -/
set_option maxHeartbeats 1500000 in
private theorem exactSetres {c last : Context} {tid task kind args v}
    (selected : c.kernel.current = some tid) (caller : c.kernel.currentTask? = some task)
    (ok : (Setresid.execute kind args).run c = .ok (v,last)) :
    last.kernel = c.kernel ∨ ∃ flag, last.kernel = c.kernel.setTask tid
      {task with credentials := (Setresid.Arguments.decode args).install kind task.credentials flag} := by
  have found : c.kernel.task? tid = some task := by simpa [KernelData.currentTask?,selected] using caller
  refine (?_ : SetresEnd c.kernel tid task (Setresid.Arguments.decode args) kind (Setresid.execute kind args)) rfl ok
  unfold Setresid.execute
  cases kind
  all_goals
    repeat' ((try dsimp +zetaHave only) <;> first
      | (with_reducible refine SetresEnd.install selected found _ (fun _ => ?_))
      | (with_reducible refine SetresEnd.current caller ?_)
      | with_reducible apply SetresEnd.ret
      | with_reducible apply SetresEnd.stop
      | (with_reducible refine SetresEnd.bind ?_ (fun _ => ?_))
      | (with_reducible refine SetresEnd.branch _ ?_ ?_)
      | with_reducible exact Walk.Reads.getState
      | with_reducible exact Walk.Reads.peekError
      | with_reducible apply Walk.Reads.errors
      | with_reducible exact Walk.Reads.task
      | with_reducible exact reads_process
      | with_reducible exact reads_current
      | with_reducible apply reads_require
      | with_reducible apply Walk.Reads.ret
      | with_reducible apply Walk.Reads.stop
      | split)

theorem knownIds_after_setres {k : KernelData} {tid raw answers cpu result}
    (kind : Setresid.Kind) (free : VM.NoKvm k) (call : KernelData.PendingSyscall k tid)
    (known : KnownIds call.task.credentials)
    (run : Syscalls.execute k (ChildTrack.setresNumber kind) raw answers cpu = .ok result) :
    ∀ t, result.kernel.task? tid = some t → KnownIds t.credentials := by
  have which : catalog.lookup (ChildTrack.setresNumber kind) = some (Handler.returning (Setresid.execute kind)) := by
    cases kind <;> rfl
  obtain ⟨v,last,space,post,body,out,sweep,kernel⟩ := Files.dispatch_return which run
  obtain ⟨sel,found,_⟩ := pendingSyscall_lookup call
  have row : k.currentTask? = some call.task := by simp [KernelData.currentTask?,sel,found]
  have effect := exactSetres sel row body
  have clean : VM.NoKvm last.kernel := by
    rcases effect with e | ⟨_, e⟩ <;> rw [e] <;> exact ⟨free.files,free.vms⟩
  change Kvm.releaseUnheld space last = .ok ((),post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ clean.allKvmReferenced] at sweep
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  intro t seen
  rw [kernel] at seen
  rcases effect with e | ⟨flag, e⟩
  · rw [e,found] at seen
    cases seen; exact known
  · simp only [e,task?_setTask,if_pos rfl] at seen
    cases seen; exact knownIds_install known _ _ flag

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
