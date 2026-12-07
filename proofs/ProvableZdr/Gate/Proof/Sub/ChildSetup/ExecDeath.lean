import ProvableZdr.Gate.Proof.Sub.ChildSetup.ExecDeathRead
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ExecDeathCommit
import ProvableZdr.Gate.Contracts.Cleanup.OpenEvents

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.ExecDeath
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk ExecIsolation ChildExecPath

/-- For the measured setup call the first copy attempt cannot fault for stack
growth. Its event list is the result's event list after dispatch. -/
private theorem firstRun {α : Type} {body : SysM α} {ctx last : Context} {v : α}
    (no : ∀ (c : Context) (sp start count rem : Nat), c.kernel = ctx.kernel →
      body.run c ≠ .error (.input (.grewStack sp start count rem)))
    (ran : (growingStacks body).run ctx = .ok (v,last)) :
    ∃ c m, c.kernel = ctx.kernel ∧ body.run c = .ok (v,m) ∧ last.events = m.events := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  conv at ran => lhs; whnf
  split at ran
  · exact (no {ctx with failedGrowths := some []} _ _ _ _ rfl (by assumption)).elim
  · rename_i val mid ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
    exact ⟨{ctx with failedGrowths := some []},mid,rfl,ok,rfl⟩
  · contradiction

/-- An exiting execve of the setup child emits its own loader-death event
for inode 4, the inode looked up from the physical /engine path. -/
theorem event {h s w tid answers r} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (path : PathState s tid) (call : KernelData.PendingSyscall s.external tid)
    (pending : s.external.pendingSyscall? tid = some call) (nr : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (out : r.outcome = .exits) : Event.execLoaderDeath tid.toProcessId 4 ∈ r.events := by
  have mi := src.machine
  obtain ⟨cur,found,_⟩ := pendingSyscall_lookup call
  obtain ⟨_,_,only,init,initFound,_,_,apart⟩ := ExecReplyPathProof.child_start mi call nr
  have peers : ((s.external.threadsInOrder call.task.process).filter (fun x => x.1 != tid)).isEmpty = true := by
    rw [List.isEmpty_iff,List.filter_eq_nil_iff]
    rintro ⟨id,t⟩ mem
    unfold KernelData.threadsInOrder at mem
    obtain ⟨listed,group⟩ := List.mem_filter.mp (List.mem_mergeSort.mp mem)
    have row : s.external.task? id = some t := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed
    rcases only id t row with eq | eq
    · simp [eq]
    · subst id
      cases Option.some.inj (initFound.symm.trans row)
      exact (apart (by simpa using group)).elim
  rw [nr] at ran
  obtain ⟨last,body,ev⟩ := Cleanup.OpenEvents.dispatch_outcome_events
    (body := fun raw => growingStacks (Execve.execute raw)) rfl ran
  rw [out] at body
  obtain ⟨c,m,start,act,events⟩ := firstRun (CompleteNoGrowthProof.execNoGrowth call src other path pending nr) body
  change c.kernel = s.external at start
  obtain ⟨alloc, space, name, opening, _, file, _, _, _, _, _, _, _, _, _, _, work, atCommit,
      sp, copied, openingAt, opened, _, _, _, _, _, _, _, _, _, _, workIs, ready, _, done_⟩ :=
    read (ctx := c) (tid := tid) (task := call.task) (by rwa [start]) (by rwa [start]) (by rwa [start]) act
  have saved := path.saved mi other call nr
  obtain ⟨S,initial,_,literal⟩ := stable_of_pending mi other call (saved.address call) saved.1
  have nameEq : name = enginePath :=
    (literal c.kernel (by rwa [start]) space alloc name sp copied).trans (by decide : pathBytes = enginePath)
  rw [nameEq] at opened
  -- The lookup ran on the caller's kernel, or on it with the RLIMIT_NPROC flag cleared.
  have tree : opening.kernel.fileSystem = s.external.fileSystem := by
    rcases openingAt with same | same <;> rw [same, start] <;> rfl
  have four := open_engine inv tree opened
  have wf : execFile work = file.file := by rcases workIs with ⟨rfl, _⟩ | rfl <;> rfl
  have death := complete src other nr (by simpa only [start] using ready) done_
  rwa [ev,events,← four,← wf]

end ProvableZdr.Gate.Proof.Sub.ChildSetup.ExecDeath
