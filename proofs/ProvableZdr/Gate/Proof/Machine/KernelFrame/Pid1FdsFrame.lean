import ProvableZdr.Gate.Proof.Machine.KernelFrame.Pid1FdsFrameOther
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Ledger
import ProvableZdr.Gate.Proof.Machine.KernelFrame.BackedStep

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs ForkHistory Sub.Pid1OpenSites

private theorem init_ordinary {h s w answers r u es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external pid1)
    (pending : s.external.pendingSyscall? pid1 = some call)
    (step : Engine.step P s (.reply answers) = .next u es)
    (completed : Engine.completeSyscall P s pid1 r = .next u es)
    (numbers : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,9,16,34,42,61,62,228,230,318])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Pid1FdsEq s.external r.kernel := by
  have closed : [0,1,9,16,34,42,61,62,228,230,318] ⊆ closedReplyNumbers := by decide
  have splitAt : ∀ n ∈ [0,1,9,16,34,42,61,62,228,230,318],
      n ∈ descriptorMemoryCalls ∨ n ∈ [0,1,19,20] ∨ n ∈ [8,9,42,61,62,230] := by decide
  have desc : DescriptorOps s.external r.kernel := by
    rcases splitAt _ numbers with n | n | n
    · exact descriptor_memory mi call n ran
    · exact descriptor_transfer mi call n ran
    · exact descriptor_process_calls inv mi call n ran
  have rows := (Handlers.closed (.of_process mi.pid1.pid1Process mi.defaultActions)
    mi.sockets (callerTargets mi call) (ioctlSite mi call) (closed numbers) ran).1.replied
  obtain ⟨⟨_, ready, quiet⟩, _⟩ := handlerKept mi pending ran
  obtain ⟨init, finalRow, _, active, _⟩ := (Fields.Pid1.step_reply inv mi step).pid1Process.task
  obtain ⟨mid, midRow, queue⟩ := (completion ready quiet completed).rows.queues.tasks pid1 init finalRow
  obtain ⟨old, oldRow, _, table, _⟩ := rows.tasks pid1 mid midRow
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t hit
    cases Option.some.inj (hit.symm.trans oldRow)
    exact ⟨mid, midRow, table, fun _ => by simp [Task.holdsResources, (queue active).1]⟩
  · intro t tbl hit tab
    exact ⟨tbl, by simpa only [KernelData.fileTable?, desc.tables] using tab, rfl, rfl⟩
  · intro t tbl fd entry file hit tab slot opened
    obtain ⟨_, _, _, existsFile⟩ := desc.entries t.fileTable fd entry
      ⟨tbl, tab, slot, Option.isSome_of_eq_some opened⟩
    obtain ⟨after, now⟩ := Option.isSome_iff_exists.mp existsFile
    obtain ⟨before, was, status, target⟩ := rows.files.opened _ after now
    cases Option.some.inj (opened.symm.trans was)
    exact ⟨after, now, status, target⟩
  · intro _ _ _ _ file _ _ _ now
    exact rows.files.opened _ file now

open Sub.GenModel.CallerTable in
private theorem exit_stage {s tid task work answers r} (mi : MachineInv s)
    (backed : AllEntriesBacked s.external)
    (current : s.external.current = some tid) (found : s.external.task? tid = some task)
    (phase : task.phase = .exiting work)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r) :
    Pid1FdsEq s.external r.kernel := by
  obtain ⟨init, hit, group, alive, _⟩ := mi.pid1.pid1Process.task
  have off : tid ≠ pid1 := by
    rintro rfl
    cases Option.some.inj (hit.symm.trans found)
    simp [Task.exitWork, phase] at alive
  obtain ⟨diff, only, t, old, holds, apart, _⟩ := ChildCases.childApart mi found off
  cases Option.some.inj (old.symm.trans hit)
  obtain ⟨_, facts⟩ := mi.procs
  obtain ⟨_, _, ⟨tbl, table⟩, _⟩ := task_resources facts.tasks old holds
  have ap : Apart init.fileTable .namespaceInit s.external := by
    refine ⟨fun eq => off (Option.some.inj (current.symm.trans eq)), ?_, ?_, by simp [table]⟩
    · intro v got
      cases Option.some.inj (old.symm.trans got)
      exact ⟨rfl, group, alive⟩
    · intro id v ne got
      obtain rfl | bad := only id v got
      · cases Option.some.inj (found.symm.trans got)
        exact ⟨Ne.symm apart, diff⟩
      · exact (ne bad).elim
  have keep : Kept init.fileTable .namespaceInit s.external r.kernel := by
    obtain ⟨last, body, eq⟩ := ProvableZdr.Gate.Proof.Walk.runOutcome_ok ran
    rw [eq]
    unfold Syscalls.advanceExit at body
    apply stack_retries (Q := fun _ k => Kept init.fileTable .namespaceInit s.external k) _ body
    intro ctx last v growth accepted
    apply Kept.trans _ (act_advance work none accepted)
    exact growth.induct_state (A := Kept init.fileTable .namespaceInit s.external)
      (Kept.refl _) (fun k i a n region _ h => h.trans (Kept.grow k i a n region.permissions region.kind))
  have tables := (keep ap).table
  have post := (privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.BackedStep
    ProvableZdr.Gate.Proof.KernelFrame.AllEntriesBacked.advance) mi backed current found phase ran
  have dep := (childExitDeparts mi current found phase ran).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v got
    obtain ⟨u, now, _, same, h, _⟩ := dep.init v got
    exact ⟨u, now, same, h⟩
  · intro v ft got tab
    cases Option.some.inj (old.symm.trans got)
    exact ⟨ft, tables.trans tab, rfl, rfl⟩
  · intro v ft fd e f got tab slot present
    cases Option.some.inj (old.symm.trans got)
    obtain ⟨after, now⟩ := Option.isSome_iff_exists.mp (post _ ft (tables.trans tab) fd e slot)
    obtain ⟨before, was, status, target⟩ := dep.files.opened _ after now
    cases Option.some.inj (present.symm.trans was)
    exact ⟨after, now, status, target⟩
  · intro _ _ _ _ f _ _ _ now
    exact dep.files.opened _ f now

/-- The descriptor frame needs backing only at the source of this edge. -/
theorem pid1Fds_frame_at {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (backed : AllEntriesBacked s.external) (step : Engine.step P s d = .next u es)
    (decision : (∃ answers, d = .reply answers) ∨ ∃ tid answers, d = .resume tid answers)
    (skipped : NoPid1FdCompletion d s) : Pid1FdsEq s.external u.external := by
  rcases decision with ⟨answers,rfl⟩ | ⟨tid,answers,rfl⟩
  · cases reply mi step with
    | @syscall tid call r pending ran done_ _ _ ready quiet =>
      by_cases init : tid = pid1
      · subst tid
        apply Pid1FdsEq.trans _ (Pid1FdsEq.TablesOpenEq.completeSyscall ready quiet done_).toPid1FdsEq
        obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
        obtain ⟨_, _, regs⟩ := mi.pid1Ctx.pending found phase
        have splitAt : ∀ n ∈ [0,1,2,3,9,16,34,41,42,57,61,62,228,230,293,318],
            n ∉ [2,3,41,293,32,33] → n = 57 ∨ n ∈ [0,1,9,16,34,42,61,62,228,230,318] := by decide
        rcases splitAt _ regs.1.allowed (skipped answers call rfl pending) with fork | ordinary
        · exact pid1Fds_fork_result mi call (BitVec.eq_of_toNat_eq fork) ran
        · exact init_ordinary inv mi call pending step done_ ordinary ran
      · exact pid1Fds_peer_completed_of_backed inv mi backed call pending init ran done_
    | exit r current found phase ran done_ stage _ _ _ _ quiet =>
      exact (exit_stage mi backed current found phase ran).trans
        (Pid1FdsEq.TablesOpenEq.completeSyscall
          (stage.ready (.of_process mi.pid1.pid1Process mi.defaultActions)) quiet.1 done_).toPid1FdsEq
    | @start tid task ctx addr r current found phase ran done_ _ _ handled =>
      have a := Pid1FdsEq.TablesOpenEq.cloneStart ran
      have b := Pid1FdsEq.TablesOpenEq.modifyTask r.kernel tid (fun t => {t with phase := .user})
        (fun _ _ => ⟨rfl, fun _ => rfl⟩)
      have c := Pid1FdsEq.TablesOpenEq.delivery
        ((handled.started tid).2 (.of_process mi.pid1.pid1Process mi.defaultActions)) done_
      exact ((a.trans b).trans c).toPid1FdsEq
  · exact pid1Fds_resume inv mi step

end ProvableZdr.Gate.Proof.KernelFrame
