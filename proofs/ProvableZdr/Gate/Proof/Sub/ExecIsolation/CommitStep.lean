import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecImage
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecPages
import ProvableZdr.Gate.Contracts.Launch.ExecTree

/-!
# The committing `execve` in step form

`commit_image_core` is `GateContract.exec_launch_state.imageEvidence` for one accepted step: from
the invariants at the source, the step and `executed exec tid`, the handler's result `r` commits
the image of the deployment `l`, and the engine's completion of `r` is the step. The trace leaf
itself is `commit_image_handler`, which starts from the leaf's handler and completion. Both relate
the backing store `prior` over which the image is built (the kernel's at the install step, after
the caller's cleanup) to the stores of the two ends of the step:

* `exec.before.external.backing.nextPage ≤ prior.nextPage`, and the file system is the same at
  both ends, so a page of a file at `exec.after` that was allocated at `exec.before` is below
  `prior.nextPage`;
* the image's allocation bound is at most the bound at `exec.after`.

The deployment `l` is arbitrary: the facts that tie it to a boot and a request are taken as
explicit hypotheses (`ImageFacts`).
-/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs

/-- No task of a reached state has a seccomp filter, so every pending call is allowed. -/
theorem seccomp_allow {s : KernelState} {tid : Tid} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) :
    Engine.seccompVerdict s.external call = .allow := by
  obtain ⟨_, found, _⟩ := pendingSyscall_lookup call
  have filters := mi.seccomp tid call.task found
  simp [Engine.seccompVerdict, filters]

set_option maxHeartbeats 800000 in
/-- The committing reply of `execve`, from the handler's result `r` and its completion: the image
and the page bounds. This is the trace leaf `GateContract.exec_launch_state.imageEvidence`
(its `sourceInv`, `sourceMachine`, `handler` and `returned`) with the bounds added. `S` is any
property of the source kernel that the stack-growth retries of the call keep. -/
theorem commit_image_handler {h w} {exec : Edge} {tid : Tid} {r : Syscalls.Result}
    {l : Loader.Launch} (inv : Invariant installed h exec.before w) (mi : MachineInv exec.before)
    (handler : ExecHandler exec tid r)
    (done : Engine.completeSyscall P exec.before tid r = .next exec.after exec.events)
    {S : KernelData → Prop} (start : S exec.before.external)
    (grow : ∀ (call : KernelData.PendingSyscall exec.before.external tid) {c : Context}
      {id start count rem stack}, S c.kernel →
      (Execve.execute (Engine.syscallArguments call.entry.context)).run c =
        .error (.input (.grewStack id start count rem)) →
      c.kernel.mappingAt? ⟨id⟩ ((start + count) * BackingStore.pageSize) = some stack →
      S (StackGrowth.grow c.kernel ⟨id⟩ start count stack.permissions stack.kind))
    (facts : ∀ (call : KernelData.PendingSyscall exec.before.external tid) (v : ExecRead)
      (ip sp : Nat), exec.before.external.pendingSyscall? tid = some call →
      Engine.syscallNumber call.entry.context = 59 → S v.kernel →
      KernelFrame.Grows exec.before.external v.kernel → v.task = call.task →
      v.Holds (Engine.syscallArguments call.entry.context) tid ip sp r.kernel → ImageFacts v l) :
    ∃ ch prior t proc, CommittedImage r tid l ch prior t proc ∧
      exec.before.external.backing.nextPage ≤ prior.nextPage ∧
      exec.after.external.fileSystem = exec.before.external.fileSystem ∧
      ((Loader.layout Llama2c.Deploy.program Llama2c.input l ch).image Llama2c.Deploy.program
        Llama2c.input ch prior (some 4) none).backing.nextPage ≤
          exec.after.external.backing.nextPage := by
  cases handler with
  | staged answers task decision source phase ran returned =>
    exact absurd phase (KernelFrame.noExecPhase mi source)
  | direct answers call decision saved nr ran entry rsp executes =>
    obtain ⟨v, ⟨hS, grows, tree, pages⟩, same, holds⟩ := exec_read mi call nr
      (by rw [nr]; exact ran) executes
      (S := fun k => S k ∧ KernelFrame.Grows exec.before.external k ∧
        k.fileSystem = exec.before.external.fileSystem ∧
        exec.before.external.backing.nextPage ≤ k.backing.nextPage)
      ⟨start, .refl, rfl, Nat.le_refl _⟩
      (fun held failed boundary => ⟨grow call held.1 failed boundary,
        held.2.1.grow _ _ _ _ boundary, by unfold StackGrowth.grow; split <;> exact held.2.2.1,
        by rw [VM.stackGrowth_nextPage]; exact Nat.le_trans held.2.2.2 (Nat.le_add_right _ _)⟩)
    have fact := facts call v entry rsp saved nr hS grows same holds
    have img := committedImage inv tree executes holds fact
    obtain ⟨state, _⟩ := exec_return img.outcome img.current (by simp [img.task, img.signals])
      (by simp [img.task, img.notify]) done
    have ext : exec.after.external = r.kernel := congrArg (fun x : KernelState => x.external) state
    have rel := KernelFrame.release_spaces holds.free holds.sockets holds.released
    refine ⟨v.choice, v.mid.backing, v.fresh, v.group, img,
      Nat.le_trans pages holds.midPages, ?_, Nat.le_of_eq ?_⟩
    · rw [ext, rel.fs, holds.builtFiles, holds.midFiles, tree]
    · rw [ext, release_nextPage holds.free holds.sockets holds.released, holds.backing,
        (image_eq inv tree holds fact).2]

/-- The committing step of `execve`: the handler's result, the image, the completion, and the
page bounds. -/
theorem commit_image_core {h w} {exec : Edge} {tid : Tid} {l : Loader.Launch}
    (inv : Invariant installed h exec.before w) (mi : MachineInv exec.before)
    (step : Engine.step P exec.before exec.decision = .next exec.after exec.events)
    (hit : executed exec tid = true)
    {S : KernelData → Prop} (start : S exec.before.external)
    (grow : ∀ (call : KernelData.PendingSyscall exec.before.external tid) {c : Context}
      {id start count rem stack}, S c.kernel →
      (Execve.execute (Engine.syscallArguments call.entry.context)).run c =
        .error (.input (.grewStack id start count rem)) →
      c.kernel.mappingAt? ⟨id⟩ ((start + count) * BackingStore.pageSize) = some stack →
      S (StackGrowth.grow c.kernel ⟨id⟩ start count stack.permissions stack.kind))
    (facts : ∀ (r : Syscalls.Result) (call : KernelData.PendingSyscall exec.before.external tid)
      (v : ExecRead) (ip sp : Nat), exec.before.external.pendingSyscall? tid = some call →
      Engine.syscallNumber call.entry.context = 59 → S v.kernel →
      KernelFrame.Grows exec.before.external v.kernel → v.task = call.task →
      v.Holds (Engine.syscallArguments call.entry.context) tid ip sp r.kernel → ImageFacts v l) :
    ∃ r ch prior t proc, CommittedImage r tid l ch prior t proc ∧
      Engine.completeSyscall P exec.before tid r = .next exec.after exec.events ∧
      exec.before.external.backing.nextPage ≤ prior.nextPage ∧
      exec.after.external.fileSystem = exec.before.external.fileSystem ∧
      ((Loader.layout Llama2c.Deploy.program Llama2c.input l ch).image Llama2c.Deploy.program
        Llama2c.input ch prior (some 4) none).backing.nextPage ≤
          exec.after.external.backing.nextPage := by
  obtain ⟨r, handler, done⟩ := exec_handler_of_edge hit step (fun c _ => seccomp_allow mi c)
  obtain ⟨ch, prior, t, proc, img, low, tree, high⟩ :=
    commit_image_handler inv mi handler done start grow (facts r)
  exact ⟨r, ch, prior, t, proc, img, done, low, tree, high⟩

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
