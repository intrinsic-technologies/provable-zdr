import ProvableZdr.Gate.Proof.Sub.IoRetry.Frame

/-! # Retried transfers: the kernel before the final release

`trace_frame` needs a descriptor that holds the wait's description, so that the retry's final
release (`Wait.releaseOrder`) is empty. `resume_cut` drops that premise: the frame holds up to the
kernel `pre` the retry leaves before the release, and the release from `pre` is returned as an
equation. A caller that reblocks holds the description itself; a caller that returns or exits
leaves at most one checked release of the wait's description. -/

namespace ProvableZdr.Gate.Proof.Sub.IoRetry
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Extra.KernelStop (IoDescriptions)

/-- The chosen body of a retry keeps the kernel free of KVM objects and of sockets outside
AF_VSOCK (`PeerPagesResume`'s walk, read at the kernel the body leaves). -/
theorem body_free {k : KernelData} {tid : Tid} {t : Task} {e : SyscallEntry} {w : Wait}
    {op : SysM Outcome} {c mid : Context} {out : Outcome} (h : Carried k) (gate : GateWait w)
    (row : k.task? tid = some t) (pick : Resume.ChosenBody tid t e w op)
    (src : c.kernel = Resume.started k tid t e) (ran : op.run c = .ok (out, mid)) :
    VM.NoKvm mid.kernel ∧ OnlyVsockSockets mid.kernel := by
  have ready : Files.DeliveryReady (Resume.started k tid t e) := by
    refine ⟨h.2.1.root, ?_, h.2.1.actions⟩
    unfold Resume.started
    rw [task?_setTask]
    split
    · rename_i eq; subst tid; simpa only [row, Option.map_some] using h.2.1.init
    · exact h.2.1.init
  have start : (privconst% ProvableZdr.Gate.Proof.Machine.PeerPagesResume
      ProvableZdr.Gate.Proof.Fields.PeerPages.Retry.BodyState) tid k (Resume.started k tid t e) :=
    (privconst% ProvableZdr.Gate.Proof.Machine.PeerPagesResume
      ProvableZdr.Gate.Proof.Fields.PeerPages.Retry.BodyState.mk)
      (peerPages_step h.1 ((PageStep.current k (some tid)).trans (PageStep.setTask _ _ _ row rfl)))
      ready ⟨h.2.2.1.files, h.2.2.1.vms⟩ h.2.2.2
      ((KernelFrame.DescriptorRetryRows.same (k := k) (u := {k with current := some tid}) tid).trans
        (.set _ tid _))
      (fun i h => Option.some.inj h.symm)
      (fun _ => .of_same ((PageStep.current k (some tid)).trans (PageStep.setTask _ _ _ row rfl)))
      (fun peer => KernelFrame.pid1Entry_set_other _ _ peer)
  have acted := (privconst% ProvableZdr.Gate.Proof.Machine.PeerPagesResume
    ProvableZdr.Gate.Proof.Fields.PeerPages.Retry.chosen) gate pick (src ▸ start) ran
  obtain ⟨_, _, free, sockets, _, _, _, _⟩ := acted
  exact ⟨free, sockets⟩

/-- One retry, cut before its final release: the frame up to the kernel `pre` the body, the
recorded outcome and the restored selection leave, the release from `pre`, and for a caller that
`pre` shows blocked again the blocking run of the body it ran. -/
def Cut (g u : KernelData) (tid : Tid) (task : Task) (entry : SyscallEntry) (wait : Wait) : Prop :=
  ∃ (pre : KernelData) (es : List Event),
    IoRetryFrame g pre tid task entry ∧ VM.NoKvm pre ∧ OnlyVsockSockets pre ∧
    pre.releaseOpenFilesChecked (wait.releaseOrder pre.openFileHeld) = .ok (u, es) ∧
    ∀ t w', pre.task? tid = some t → t.phase = .blocked entry w' →
      ∃ (body : SysM Outcome) (c mid : Context), Resume.ChosenBody tid task entry wait body ∧
        c.kernel = Resume.started g tid task entry ∧ body.run c = .ok (.blocked, mid) ∧
        BodyPost g tid task entry .blocked mid.kernel ∧ mid.kernel.current = some tid ∧
        mid.kernel.task? tid = some t ∧ pre = {mid.kernel with current := g.current}

set_option maxHeartbeats 1000000 in
/-- One retry of a blocked transfer, cut before its final release. -/
theorem trace_cut (bodies : BodyFrames) {g u : KernelData} {tid task entry wait}
    (src : BodySource g tid task entry wait) (carried : Carried g)
    (trace : Resume.RetryTrace g u tid task entry wait) : Cut g u tid task entry wait := by
  cases trace with
  | @intro body c mid out committed es pick start ran rec release =>
  have post := bodies src pick start ran
  have free := body_free carried src.transfer.gate src.found pick start ran
  obtain ⟨new, row, proc, space, robust, pending, phase⟩ := post.self
  have selOf (out' : Outcome) (k' : KernelData) (id : Tid)
      (got : Resume.restoredSelection g k' out' = some id) : g.current = some id := by
    unfold Resume.restoredSelection at got
    split at got
    · exact Option.eq_some_of_filter_eq_some got
    · exact got
  cases rec with
  | returns tid' task' value cur found' =>
    -- ChildResume reshape: `Recorded` takes the entry as an index and `.returns` has no phase premise.
    simp only [OutPhase] at phase
    obtain ⟨on, _⟩ := phase
    obtain rfl : tid' = tid := Option.some.inj (cur.symm.trans on)
    obtain rfl : task' = new := Option.some.inj (found'.symm.trans row)
    have here : (mid.kernel.setTask tid' (Resume.returnedTask task' entry wait value)).task? tid' =
        some (Resume.returnedTask task' entry wait value) := by
      simp only [task?_setTask, ↓reduceIte]
    refine ⟨{(mid.kernel.setTask tid' (Resume.returnedTask task' entry wait value)) with
      current := Resume.restoredSelection g
        (mid.kernel.setTask tid' (Resume.returnedTask task' entry wait value)) (.returns value)}, es, ?_,
      ⟨free.1.files, free.1.vms⟩, free.2, release, ?_⟩
    · refine frame_of_final post ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun id h => selOf (.returns value) (mid.kernel.setTask tid' (Resume.returnedTask task' entry wait value)) id h) (fun id ne => ?_) ?_
      · change (mid.kernel.setTask tid' _).task? id = _
        simp only [task?_setTask, Ne.symm ne, ↓reduceIte]
      · refine ⟨Resume.returnedTask task' entry wait value, here, proc, space, robust, pending, ?_, ?_⟩
        · intro w got
          unfold Resume.returnedTask Task.exitWork at got
          revert got
          cases Errno.restartCode? value <;> intro got <;> cases got
        · unfold Resume.returnedTask RetryPhase
          dsimp only
          split
          · exact .inr (.inl ⟨_, rfl⟩)
          · exact .inl ⟨_, rfl⟩
    · intro t w' got blocked
      have same : some (Resume.returnedTask task' entry wait value) = some t := here.symm.trans got
      cases same
      unfold Resume.returnedTask at blocked
      dsimp only at blocked
      split at blocked <;> cases blocked
  | blocked task' entry' reason cur ph =>
    have again := phase
    simp only [OutPhase] at phase
    obtain ⟨on, w, blocked⟩ := phase
    refine ⟨{mid.kernel with current := Resume.restoredSelection g mid.kernel .blocked}, es, ?_,
      ⟨free.1.files, free.1.vms⟩, free.2, release, ?_⟩
    · refine frame_of_final post ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun id h => selOf .blocked mid.kernel id h) (fun id ne => rfl) ?_
      refine ⟨new, row, proc, space, robust, pending, ?_, .inr (.inr (.inl ⟨w, blocked⟩))⟩
      intro w' got
      simp [Task.exitWork, blocked] at got
    · intro t w' got _
      exact ⟨body, c, mid, pick, start, ran, post, on, got, rfl⟩
  | exits =>
    simp only [OutPhase] at phase
    obtain ⟨child, work, exiting, store, held⟩ := phase
    refine ⟨{mid.kernel with current := Resume.restoredSelection g mid.kernel .exits}, es, ?_,
      ⟨free.1.files, free.1.vms⟩, free.2, release, ?_⟩
    · refine frame_of_final post ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun id h => selOf .exits mid.kernel id h) (fun id ne => rfl) ?_
      refine ⟨new, row, proc, space, robust, pending, ?_, .inr (.inr (.inr ⟨child, work, exiting⟩))⟩
      intro w' got
      simp only [Task.exitWork, exiting, Option.some.injEq] at got
      subst got
      exact ⟨store, held⟩
    · intro t w' got blocked
      have same : some new = some t := row.symm.trans got
      cases same
      rw [exiting] at blocked
      cases blocked

/-- One attempt (no stack growth) of the resume of a blocked transfer, cut before its release. -/
theorem attempt_cut (bodies : BodyFrames) {tid : Tid} {c last : Context} {v} {task entry wait}
    (held : Carried c.kernel) (found : c.kernel.task? tid = some task)
    (blocked : task.phase = .blocked entry wait) (transfer : TransferWait wait)
    (solo : ∀ id t, c.kernel.task? id = some t → t.process = task.process → id = tid)
    (childPipe : tid ≠ pid1 → (∃ f b n, wait = .pipeRead f b n) ∨ (∃ f bs n, wait = .pipeReadv f bs n) ∨
      (∃ f b n d, wait = .pipeWrite f b n d) ∨ (∃ f bs n d, wait = .pipeWritev f bs n d))
    (ran : (withDriverReleaseOnCompletion tid (resumeStep tid)).run c = .ok (v, last)) :
    Cut c.kernel last.kernel tid task entry wait := by
  have waits : ∀ t e w, c.kernel.task? tid = some t → t.phase = .blocked e w → GateWait w := by
    intro t e w got ph
    obtain rfl : task = t := Option.some.inj (found.symm.trans got)
    obtain ⟨rfl, rfl⟩ := Task.Phase.blocked.inj (blocked.symm.trans ph)
    exact transfer.gate
  unfold withDriverReleaseOnCompletion at ran
  have tail := Transfers.run_get_bind ran
  split at tail
  rotate_left
  · cases tail
  obtain ⟨value, mid, act, tail⟩ := run_bind_ok tail
  obtain ⟨t, e, w, found', phase, away, _, trace⟩ := Resume.resumeStep_trace held.2.1 held.2.2.2 waits act
  obtain rfl : task = t := Option.some.inj (found.symm.trans found')
  obtain ⟨rfl, rfl⟩ := Task.Phase.blocked.inj (blocked.symm.trans phase)
  have cut := trace_cut bodies
    ⟨found, blocked, transfer, away, held.2.1, held.2.2.1, held.2.2.2, solo, childPipe⟩ held trace
  have state := ((privconst% ProvableZdr.Gate.Proof.Machine.PeerPagesResume
    ProvableZdr.Gate.Proof.Fields.PeerPages.Retry.traced) held transfer.gate found trace).1
  have tail := Transfers.run_get_bind tail
  split at tail
  · obtain ⟨_, next, sweep, fin⟩ := run_bind_ok tail
    cases fin
    change Kvm.releaseUnheld _ mid = .ok (_, _) at sweep
    rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ state.2.2.1.allKvmReferenced] at sweep
    cases sweep
    exact cut
  · cases tail
    exact cut

/-- The resume of a blocked transfer: stack growths of the caller's own space up to a kernel `g`,
then one attempt from `g`, cut before its release. -/
theorem resume_cut (bodies : BodyFrames) (growth : RetryGrowthOwn) {tid : Tid} {c last : Context} {v}
    {task entry wait} (held : Carried c.kernel) (found : c.kernel.task? tid = some task)
    (blocked : task.phase = .blocked entry wait) (transfer : TransferWait wait)
    (solo : ∀ id t, c.kernel.task? id = some t → t.process = task.process → id = tid)
    (childPipe : tid ≠ pid1 → (∃ f b n, wait = .pipeRead f b n) ∨ (∃ f bs n, wait = .pipeReadv f bs n) ∨
      (∃ f b n d, wait = .pipeWrite f b n d) ∨ (∃ f bs n d, wait = .pipeWritev f bs n d))
    (ran : (Syscalls.resume tid).run c = .ok (v, last)) :
    ∃ g, Grown task.space c.kernel g ∧ KernelFrame.Grows c.kernel g ∧
      Cut g last.kernel tid task entry wait := by
  have taskOf {g : KernelData} (grown : Grown task.space c.kernel g) (id : Tid) :
      g.task? id = c.kernel.task? id := by
    simp only [KernelData.task?, grown.tasks]
  unfold Syscalls.resume at ran
  refine KernelFrame.stack_retries_with
    (S := fun g => Grown task.space c.kernel g ∧ KernelFrame.Grows c.kernel g ∧ Carried g)
    (Q := fun _ k => ∃ g, Grown task.space c.kernel g ∧ KernelFrame.Grows c.kernel g ∧
      Cut g k tid task entry wait)
    ⟨Grown.refl _ _, .refl, held⟩ ?_ ?_ ran
  · intro c' id start count rem stack ⟨grown, grows, now⟩ failed lookup
    obtain rfl : id = task.space.val :=
      growth ((taskOf grown tid).trans found) blocked transfer now.2.1 now.2.2.2 failed
    refine ⟨grown.trans (Grown.grow _ _ _ _ _ _), .grow grows _ _ _ _ lookup,
      peerPages_step now.1 (PageStep.retryGrowth lookup), ?_⟩
    unfold StackGrowth.grow
    split <;>
      exact ⟨⟨now.2.1.root, now.2.1.init, now.2.1.actions⟩, ⟨now.2.2.1.files, now.2.2.1.vms⟩, now.2.2.2⟩
  · intro c' u value ⟨grown, grows, now⟩ done
    exact ⟨_, grown, grows, attempt_cut bodies now ((taskOf grown tid).trans found) blocked transfer
      (fun id t got same => solo id t ((taskOf grown id).symm.trans got) same) childPipe done⟩

end ProvableZdr.Gate.Proof.Sub.IoRetry
