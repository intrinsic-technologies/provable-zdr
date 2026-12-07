import ProvableZdr.Gate.Proof.Machine.Fields.MasksExitStages
import ProvableZdr.Gate.Proof.Machine.Fields.MasksReplySimple
import ProvableZdr.Gate.Proof.Machine.ChildCaseSteps

namespace ProvableZdr.Gate.Proof.MaskSteps
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs Walk


private theorem commit {ctx last : Context} {pid : ProcessId} {status : ExitStatus}
    {members : List (Tid × Task)} (h : ExitState ctx.kernel)
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run
      ctx = .ok (members, last)) : ExitState last.kernel := by
  rw [Files.commit_group_eq] at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  cases chosen : ctx.kernel.process? pid with
  | none => rw [chosen] at ran; contradiction
  | some group =>
    rw [chosen] at ran
    cases ran
    exact (h.scheduled (ScheduleRows.group_exit ctx.kernel pid group status (ctx.kernel.threadsInOrder pid))).tables rfl rfl

private theorem stages {s : KernelData} {tid : Tid} {task : Task} (lone : Lone s tid task)
    {stages : List Task.ExitStage} {clear : Option Bool} {ctx last : Context} {v : Unit}
    (h : ExitState ctx.kernel) (departs : Departs s ctx.kernel) (sockets : OnlyVsockSockets ctx.kernel)
    (ran : (Exit.runStages tid stages clear).run ctx = .ok (v, last)) :
    ExitState last.kernel := by
  unfold Exit.runStages at ran
  try dsimp only at ran
  obtain ⟨_, mid, looped, tail⟩ := run_bind_ok ran
  cases tail
  refine (loop_kept (I := fun g => ExitState g ∧ Departs s g ∧ OnlyVsockSockets g) _ _
    (fun due _ c l v inv body => ?_) ⟨h, departs, sockets⟩ looped).1
  have body := Transfers.run_get_bind body
  try dsimp only at body
  split at body
  · rename_i work heq
    split at body
    · obtain ⟨_, c1, set, rest⟩ := run_bind_ok body
      cases set
      obtain ⟨_, c2, advanced, tail⟩ := run_bind_ok rest
      cases tail
      obtain ⟨cur, got, exiting⟩ : ∃ cur, c.kernel.task? tid = some cur ∧
          cur.phase = .exiting work := by
        cases found : c.kernel.task? tid with
        | none => rw [found] at heq; cases heq
        | some cur =>
          rw [found] at heq
          simp only [Option.bind_some] at heq
          refine ⟨cur, rfl, ?_⟩
          unfold Task.exitWork at heq
          split at heq
          · rename_i w ph; cases heq; exact ph
          · cases heq
      have selected := Departs.select c.kernel tid lone.child (fun t e f ph => by
        obtain rfl := Option.some.inj (got.symm.trans f)
        rw [exiting] at ph
        cases ph)
      obtain ⟨⟨reached, _⟩, socks⟩ := lone.stage
        (ctx := { c with kernel := { c.kernel with current := some tid } })
        (inv.2.1.trans selected) (fun id sock g => inv.2.2 id sock g) rfl got exiting advanced
      exact ⟨stage_state lone (ctx := {c with kernel := {c.kernel with current := some tid}})
        (inv.1.tables rfl rfl) (inv.2.1.trans selected) (fun id sock g => inv.2.2 id sock g)
        rfl got exiting advanced, reached, socks⟩
    · cases body; exact inv
  · cases body; exact inv

private theorem group {s : KernelData} {tid : Tid} {task : Task} (lone : Lone s tid task)
    {status : BitVec 32} {ctx last : Context} {out : Outcome}
    (h : ExitState ctx.kernel) (start : Quiet s ctx.kernel) (sockets : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some tid)
    (ran : (Exit.group status).run ctx = .ok (out, last)) :
    Rows last.kernel := by
  have lookup (t : Tid) : ctx.kernel.task? t = s.task? t := by
    simp only [KernelData.task?, start.tasks]
  unfold Exit.group at ran
  obtain ⟨caller, c1, gotCurrent, ran⟩ := run_bind_ok ran
  obtain ⟨eq1, selected⟩ := run_getCurrent gotCurrent
  rw [eq1] at ran
  clear eq1 gotCurrent c1
  obtain rfl : tid = caller := Option.some.inj (current.symm.trans selected)
  obtain ⟨running, c2, gotTask, ran⟩ := run_bind_ok ran
  obtain ⟨eq2, cur⟩ := run_getCurrentTask gotTask
  rw [eq2] at ran
  clear eq2 gotTask c2
  obtain rfl : task = running := by
    simpa [KernelData.currentTask?, current, lookup, lone.found] using cur
  have ran := Transfers.run_get_bind ran
  try dsimp only at ran
  obtain ⟨_, c3, checked, ran⟩ := run_bind_ok ran
  rw [Files.check_init_exit_eq] at checked
  cases allowed : task.process.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
  | error err => rw [allowed] at checked; contradiction
  | ok unit =>
    simp only [allowed, liftRequire] at checked
    cases checked
    obtain ⟨members, c4, committed, ran⟩ := run_bind_ok ran
    obtain ⟨memEq, departs⟩ := Departs.commitGroup committed
    have m4 := commit h committed
    have copied := (Files.commit_group_frame committed).2
    have socks4 : OnlyVsockSockets c4.kernel := fun id sock got =>
      sockets id sock (by simpa only [KernelData.socket?, copied.sockets] using got)
    have reached4 : Departs s c4.kernel := (Departs.of_quiet start).trans departs
    have ran := run_unless ran
    obtain ⟨yield, c5, asked, ran⟩ := run_bind_ok ran
    -- lean-x86: the yield and the last holder are read by choice readers
    -- (as in Machine.ProcessExitGroup).
    have same5 := Reads.yieldChoice asked
    split at ran
    · obtain ⟨_, c6, set, tail⟩ := run_bind_ok ran
      cases set
      cases tail
      exact (same5 ▸ m4.1 : Rows c5.kernel).tables rfl rfl
    · have ran := Transfers.run_get_bind ran
      try dsimp only at ran
      obtain ⟨choice, c6, read, ran⟩ := run_bind_ok ran
      have same6 := Reads.lastHolder _ _ read
      have reached6 : Departs s c6.kernel := by rw [same6, same5]; exact reached4
      have socks6 : OnlyVsockSockets c6.kernel := by rw [same6, same5]; exact socks4
      have others : ∀ x ∈ c5.kernel.tasks.toList,
          (x.fst != tid && members.any fun m => m.fst == x.fst) = false := by
        intro x _
        by_cases self : x.fst = tid
        · simp [self]
        · have none : (members.any fun m => m.fst == x.fst) = false := by
            apply List.any_eq_false.mpr
            rintro ⟨a, b⟩ mem
            rw [memEq] at mem
            unfold KernelData.threadsInOrder at mem
            obtain ⟨listed, grouped⟩ := List.mem_filter.mp (List.mem_mergeSort.mp mem)
            have was : s.task? a = some b := by
              rw [← lookup]
              simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using
                Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed
            have same : b.process = task.process := by simpa using grouped
            rcases lone.alone a b was with mine | isInit
            · subst mine
              simp only [beq_iff_eq]
              exact fun eq => self eq.symm
            · obtain ⟨init, initFound, _, _, apart⟩ := lone.init
              subst isInit
              obtain rfl : init = b := Option.some.inj (initFound.symm.trans was)
              exact (apart same).elim
          simp [none]
      have finish : ∀ {clear : Option Bool} {f : Tid × Task → PUnit → SysM (ForInStep PUnit)}
          {c l : Context} {o : Outcome},
          ExitState c.kernel → Departs s c.kernel → OnlyVsockSockets c.kernel → c.kernel = c5.kernel →
          (∀ x r, (x.fst != tid && members.any fun m => m.fst == x.fst) = false →
            f x r = pure (ForInStep.yield PUnit.unit)) →
          (do
            Exit.runStages tid [.cleanup, .release, .notify] clear
            forIn c5.kernel.tasks.toList PUnit.unit f
            pure Outcome.exits).run c = .ok (o, l) →
          Rows l.kernel := by
        intro clear f c l o prior reached socks _ idle body
        obtain ⟨_, c7, staged, body⟩ := run_bind_ok body
        have arrived := stages lone prior reached socks staged
        obtain ⟨_, c8, looped, tail⟩ := run_bind_ok body
        cases tail
        refine loop_kept (I := Rows) _ _ (fun x mem c l v inv step => ?_) arrived.1 looped
        rw [idle x ⟨⟩ (others x mem)] at step
        cases step
        exact inv
      obtain ⟨holder, admitted⟩ := choice
      try dsimp only at ran
      exact finish (same6 ▸ same5 ▸ m4) reached6 socks6 same6
        (fun x r off => by simp only [off, Bool.false_eq_true, ↓reduceIte]) ran

theorem exit_group_rows {h s w answers t r} (inv : Invariant installed h s w)
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external t)
    (number : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Rows r.kernel := by
  obtain ⟨current, found, phase⟩ := pendingSyscall_lookup call
  have child : t ≠ Spec.Gate.pid1 := by
    rintro rfl
    obtain ⟨pc, _, registers⟩ := mi.pid1Ctx.pending found phase
    have listed := registers.1.allowed
    rw [number] at listed
    exact absurd listed (by decide)
  have lone := ChildCases.loneChild inv mi found child
  obtain ⟨_,old⟩ := mi.procs
  rw [number] at ran
  apply Masked.dispatch (Rows.of_fields mi.masks)
    (handler := fun raw => LinuxUser.Syscalls.growingStacks
      (LinuxUser.Syscalls.ExitGroup.execute (raw.arg1.setWidth 32))) rfl
    (fun body => Walk.retry_exit (P := fun g => Quiet s.external g ∧ OnlyVsockSockets g)
      (Q := fun _ g => Rows g)
      (fun g id start count permissions kind held =>
        ⟨held.1.trans (Quiet.grow g id start count permissions kind), fun sid sock got =>
          held.2 sid sock ((privconst% ProvableZdr.Gate.Proof.Machine.ChildCaseSteps ProvableZdr.Gate.Proof.ChildCases.grow_socket) g id start count permissions kind sid ▸ got)⟩)
      (fun {ctx l v} held stage =>
        group lone ⟨(Rows.of_fields mi.masks).tables held.1.tasks held.1.processes, old.waits.of_tasks held.1.tasks⟩ held.1 held.2 (held.1.current.trans current) stage)
      ⟨.refl _, mi.sockets⟩ body)
    ran


end ProvableZdr.Gate.Proof.MaskSteps
