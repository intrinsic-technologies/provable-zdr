import ProvableZdr.Gate.Proof.Sub.MTruncate.SurviveExit
import ProvableZdr.Gate.Proof.Machine.Fields.MasksReplyKill
import ProvableZdr.Gate.Proof.Machine.Fields.MasksReplyExitGroup

/-! Process survival through `ioctl`, PID 1's `kill` and a child's `exit_group`.

The `ioctl` walk is the signal-mask walk's (`MaskSteps.ioctl_rows`). PID 1's `kill` of a child
wakes a recipient, queues SIGKILL and may commit the group to its exit (`ChildKillEffect`), which
only updates rows. A child's `exit_group` commits its group and, alone in it, runs every exit
stage at once (`Exit.runStages`). The walk follows `MaskSteps.exit_group_rows`, which carries
`ExitState` through the stages; the cleanup stage reads its `GateWaits`. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate.Survive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk Transfers

namespace Keeps

theorem wake (q : ProcessId) (k : KernelData) (pid : ProcessId) (tid : Tid) (sig : Nat) :
    Keeps q k (k.wakeForSignal pid tid sig).1 := by
  intro mem
  unfold KernelData.wakeForSignal
  dsimp only [Id.run, pure, bind]
  repeat' split
  all_goals first
    | exact mem
    | exact modifyTask q _ _ _ mem
    | exact modifyTask q _ _ _ (modifyProcess q _ _ _ mem)

end Keeps

/-! ## `ioctl` -/

private theorem ioctlBody {q : ProcessId} (args : LinuxUser.Syscalls.Ioctl.Arguments) {ctx last : Context}
    {out} (m : Present q ctx.kernel) (site : IoctlSite args.descriptor.toNat ctx.kernel)
    (ran : (LinuxUser.Syscalls.Ioctl.execute args).run ctx = .ok (out,last)) : Present q last.kernel := by
  have nsm (a b) : Held q (Nsm.ioctl a b) := Held.setter (SetterFrame.nsm_ioctl a b)
  unfold LinuxUser.Syscalls.Ioctl.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, c1, tableRan, tail⟩ := run_bind_ok tail
  obtain ⟨rfl, found⟩ := run_getFileTable tableRan
  obtain ⟨d, c2, dRan, tail⟩ := run_bind_ok tail
  have kept := Reads.descriptor _ _ _ dRan
  have prior : Present q c2.kernel := kept ▸ m
  cases d with
  | none => cases tail; exact prior
  | some d =>
    have number := run_descriptorContext dRan
    have kind := site table d.entry d.openFile found (number ▸ d.descriptorPresent) d.openFilePresent
    dsimp only at tail
    -- lean-x86: `Ioctl.execute` hands a found descriptor straight to `FileOperations.ioctl`.
    unfold LinuxUser.Syscalls.Files.FileOperations.ioctl at tail
    rcases kind with ⟨node,eq⟩ | ⟨pipe,eq⟩
    · simp only [eq] at tail
      unfold DriverFile.ioctl at tail
      suffices action : Held q _ from action prior tail
      repeat' first
        | with_reducible apply nsm
        | with_reducible apply Held.mapped
        | survive_keep_walk
    · simp only [eq] at tail
      suffices action : Held q _ from action prior tail
      repeat' survive_keep_walk

theorem ioctl {q : ProcessId} {k : KernelData} {raw : RawArguments} {answers cpu r} (m : Present q k)
    (site : IoctlSite (raw.arg1.setWidth 32).toNat k) (ran : Syscalls.execute k 16 raw answers cpu = .ok r) :
    Present q r.kernel := by
  apply dispatch m (handler := fun a => growingStacks (LinuxUser.Syscalls.Ioctl.execute (.decode a))) rfl _ ran
  intro last out run
  exact Contracts.Sink.growing_stacks_preserves _
    (fun k => Present q k ∧ IoctlSite (raw.arg1.setWidth 32).toNat k) (Present q)
    (fun _ _ _ h => ioctlBody _ h.1 h.2)
    (fun _ a b c d e h => ⟨Keeps.stackGrow q _ a b c d e h.1, h.2.grow a b c d e⟩) ⟨m,site⟩ run

/-! ## PID 1's `kill` -/

theorem kill {h s w answers r} {q : ProcessId} (inv : Invariant installed h s w) (mi : MachineInv s)
    (m : Present q s.external)
    (p : KernelData.PendingSyscall s.external pid1) (number : (Engine.syscallNumber p.entry.context).toNat = 62)
    (ran : Syscalls.execute s.external 62 (Engine.syscallArguments p.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Present q r.kernel := by
  let args := Engine.syscallArguments p.entry.context
  obtain ⟨selected,present,phase⟩ := pendingSyscall_lookup p
  obtain ⟨active,sig⟩ := inv.endpoint.refined.kill.pending p.task p.entry present (.inl phase) number
  obtain ⟨_,_,tid,_,_,_,_,lo,hi,idArg,groupAt,family,groupFound,_⟩ := active
  have decoded : (⟨(args.arg1.setWidth 32).toNat⟩ : Tid) = tid := by
    simpa only [args, idArg] using Contracts.Attempt.setWidth_tid hi
  have idNat : (args.arg1.setWidth 32).toNat = tid.val := congrArg Tid.val decoded
  have repr : 2 * (args.arg1.setWidth 32).toNat < 2^32 := by
    rw [idNat]
    change tid.val < 2^22 at hi
    omega
  have idInt := BitVec.toInt_eq_toNat_of_lt repr
  obtain ⟨parent,lookup,owner,_⟩ := inv.endpoint.pid1Process.task
  obtain rfl := Option.some.inj (lookup.symm.trans present)
  apply dispatch m (handler := Kill.execute) rfl _ ran
  intro last out body
  obtain ⟨_, _, changed, _⟩ := Contracts.Sink.kill_child_effect args
    (ctx := {kernel := s.external,answers,cpu := Engine.cpuInfo P}) selected present owner
    (group := tid.toProcessId) (by simpa only [decoded] using groupAt) groupFound
    (by intro eq; have same := congrArg ProcessId.val eq; change tid.val = 1 at same; omega)
    (by change ((Engine.syscallArguments p.entry.context).arg2.setWidth 32).toNat = _; rw [sig]; rfl)
    (by rw [idInt,idNat]; omega) (by rw [idInt,idNat]; exact_mod_cast hi) body
  rw [decoded] at changed
  generalize src : s.external = k at changed m
  generalize dst : last.kernel = u at changed ⊢
  cases changed with
  | unchanged => exact m
  | queued entries absent => exact Keeps.modifyProcess _ _ _ _ (Keeps.wake _ _ _ _ _ m)
  | committed entries =>
    exact Keeps.modifyProcess _ _ _ _ (Keeps.modifyProcess _ _ _ _ (Keeps.wake _ _ _ _ _ m))

/-! ## A child's `exit_group` -/

private theorem commitKeep {q : ProcessId} {ctx last : Context} {pid : ProcessId} {status : ExitStatus}
    {members : List (Tid × Task)} (h : MaskSteps.ExitState ctx.kernel) (m : Present q ctx.kernel)
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run
      ctx = .ok (members, last)) : MaskSteps.ExitState last.kernel ∧ Present q last.kernel := by
  rw [Files.commit_group_eq] at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  cases chosen : ctx.kernel.process? pid with
  | none => rw [chosen] at ran; contradiction
  | some group =>
    rw [chosen] at ran
    cases ran
    have kept := ScheduleRows.group_exit ctx.kernel pid group status (ctx.kernel.threadsInOrder pid)
    exact ⟨(h.scheduled kept).tables rfl rfl, Keeps.of_rows kept q m⟩

private theorem stagesKeep {q : ProcessId} {s : KernelData} {tid : Tid} {task : Task} (lone : Lone s tid task)
    (facts : ExitFacts s)
    {stages : List Task.ExitStage} {clear : Option Bool} {ctx last : Context} {v : Unit}
    (h : MaskSteps.ExitState ctx.kernel) (departs : Departs s ctx.kernel) (sockets : OnlyVsockSockets ctx.kernel)
    (m : Present q ctx.kernel)
    (ran : (Exit.runStages tid stages clear).run ctx = .ok (v, last)) : Present q last.kernel := by
  unfold Exit.runStages at ran
  try dsimp only at ran
  obtain ⟨_, mid, looped, tail⟩ := run_bind_ok ran
  cases tail
  refine (loop_kept (I := fun g => MaskSteps.ExitState g ∧ Departs s g ∧ OnlyVsockSockets g ∧ Present q g) _ _
    (fun due _ c l v inv body => ?_) ⟨h, departs, sockets, m⟩ looped).2.2.2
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
        (inv.2.1.trans selected) (fun id sock g => inv.2.2.1 id sock g) rfl got exiting advanced
      have group : cur.process ≠ .namespaceInit := by
        obtain ⟨old, was, _, _, proc, _⟩ := inv.2.1.tasks tid cur got
        obtain rfl := Option.some.inj (lone.found.symm.trans was)
        rw [proc]
        exact lone.group
      have kept := Survive.stage (ctx := { c with kernel := { c.kernel with current := some tid } })
        inv.2.2.2 (facts.departs (inv.2.1.trans selected)) inv.1.2 (fun id sock g => inv.2.2.1 id sock g)
        rfl got lone.child group advanced
      exact ⟨MaskSteps.stage_state lone (ctx := {c with kernel := {c.kernel with current := some tid}})
        (inv.1.tables rfl rfl) (inv.2.1.trans selected) (fun id sock g => inv.2.2.1 id sock g)
        rfl got exiting advanced, reached, socks, kept.2⟩
    · cases body; exact inv
  · cases body; exact inv

private theorem groupKeep {q : ProcessId} {s : KernelData} {tid : Tid} {task : Task} (lone : Lone s tid task)
    (facts : ExitFacts s)
    {status : BitVec 32} {ctx last : Context} {out : Outcome}
    (h : MaskSteps.ExitState ctx.kernel) (start : Quiet s ctx.kernel) (sockets : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some tid) (m : Present q ctx.kernel)
    (ran : (Exit.group status).run ctx = .ok (out, last)) :
    Present q last.kernel := by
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
    have m4 := commitKeep h m committed
    have copied := (Files.commit_group_frame committed).2
    have socks4 : OnlyVsockSockets c4.kernel := fun id sock got =>
      sockets id sock (by simpa only [KernelData.socket?, copied.sockets] using got)
    have reached4 : Departs s c4.kernel := (Departs.of_quiet start).trans departs
    have ran := run_unless ran
    obtain ⟨yield, c5, asked, ran⟩ := run_bind_ok ran
    -- lean-x86: the yield and the last holder are read by choice readers
    -- (as in Fields.MasksReplyExitGroup).
    have same5 := Reads.yieldChoice asked
    split at ran
    · obtain ⟨_, c6, set, tail⟩ := run_bind_ok ran
      cases set
      cases tail
      exact (same5 ▸ m4.2 : Present q c5.kernel)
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
          MaskSteps.ExitState c.kernel → Departs s c.kernel → OnlyVsockSockets c.kernel → Present q c.kernel →
          c.kernel = c5.kernel →
          (∀ x r, (x.fst != tid && members.any fun m => m.fst == x.fst) = false →
            f x r = pure (ForInStep.yield PUnit.unit)) →
          (do
            Exit.runStages tid [.cleanup, .release, .notify] clear
            forIn c5.kernel.tasks.toList PUnit.unit f
            pure Outcome.exits).run c = .ok (o, l) →
          Present q l.kernel := by
        intro clear f c l o prior reached socks present _ idle body
        obtain ⟨_, c7, staged, body⟩ := run_bind_ok body
        have arrived := stagesKeep lone facts prior reached socks present staged
        obtain ⟨_, c8, looped, tail⟩ := run_bind_ok body
        cases tail
        refine loop_kept (I := Present q) _ _ (fun x mem c l v inv step => ?_) arrived looped
        rw [idle x ⟨⟩ (others x mem)] at step
        cases step
        exact inv
      obtain ⟨holder, admitted⟩ := choice
      try dsimp only at ran
      exact finish (same6 ▸ same5 ▸ m4.1) reached6 socks6 (same6 ▸ same5 ▸ m4.2) same6
        (fun x r off => by simp only [off, Bool.false_eq_true, ↓reduceIte]) ran

theorem exitGroup {h s w answers t r} {q : ProcessId} (inv : Invariant installed h s w)
    (mi : MachineInv s) (m : Present q s.external) (empty : InitActionsEmpty s.external)
    (call : KernelData.PendingSyscall s.external t)
    (number : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Present q r.kernel := by
  obtain ⟨current, found, phase⟩ := pendingSyscall_lookup call
  have child : t ≠ Spec.Gate.pid1 := by
    rintro rfl
    obtain ⟨pc, _, registers⟩ := mi.pid1Ctx.pending found phase
    have listed := registers.1.allowed
    rw [number] at listed
    exact absurd listed (by decide)
  have lone := ChildCases.loneChild inv mi found child
  obtain ⟨_,old⟩ := mi.procs
  have facts : ExitFacts s.external := by
    refine ⟨old.parents, old.initParent, fun t got => ?_, empty⟩
    obtain ⟨t0, f0, p0, _⟩ := mi.pid1.pid1Process.task
    obtain rfl := Option.some.inj (f0.symm.trans got)
    exact p0
  rw [number] at ran
  apply dispatch m
    (handler := fun raw => LinuxUser.Syscalls.growingStacks
      (LinuxUser.Syscalls.ExitGroup.execute (raw.arg1.setWidth 32))) rfl
    (fun body => Walk.retry_exit (P := fun g => Quiet s.external g ∧ OnlyVsockSockets g)
      (Q := fun _ g => Present q g)
      (fun g id start count permissions kind held =>
        ⟨held.1.trans (Quiet.grow g id start count permissions kind), fun sid sock got =>
          held.2 sid sock (KernelFrame.grow_socket g id start count permissions kind sid ▸ got)⟩)
      (fun {ctx l v} held stage =>
        groupKeep lone facts ⟨(MaskSteps.Rows.of_fields mi.masks).tables held.1.tasks held.1.processes,
          old.waits.of_tasks held.1.tasks⟩ held.1 held.2 (held.1.current.trans current)
          (Keeps.of_quiet held.1 m) stage)
      ⟨.refl _, mi.sockets⟩ body)
    ran

end ProvableZdr.Gate.Proof.Sub.MTruncate.Survive
