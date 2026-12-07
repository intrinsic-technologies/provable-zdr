import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigExit
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigHandlers
import ProvableZdr.Gate.Proof.Machine.Fields.MasksReplyExitGroup

/-! # `SigStep` through `exit_group` (231)

`Exit.group` by the lone child (`Walk.Lone`): the group exit is committed (`startGroup_shape`), and
unless the reply yields the caller's stages run in place, each one by `advance_sig`; no other task
belongs to the group, so the member loop does nothing. `Lone` and `Departs` carry the stage site
facts (its group is not namespace init, no group names it as parent). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs Walk

/-- One exit stage of the lone child, at a kernel `Departs` reaches from its base. -/
theorem lone_advance_sig {s : KernelData} {tid : Tid} {task : Task} (lone : Lone s tid task)
    {ctx last : Context} {work : Task.ExitWork} {clear : Option Bool} {out : Outcome} {cur : Task}
    (departs : Departs s ctx.kernel) (sockets : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some tid) (got : ctx.kernel.task? tid = some cur)
    (phase : cur.phase = .exiting work)
    (ran : (Exit.advance work clear).run ctx = .ok (out, last)) :
    SigStep tid ctx.kernel last.kernel := by
  obtain ⟨old, was, _, _, group, _⟩ := departs.tasks tid cur got
  obtain rfl : task = old := Option.some.inj (lone.found.symm.trans was)
  exact KfSigkill.advance_sig sockets current got phase (group ▸ lone.group)
    (fun pid g row => by
      obtain ⟨g0, was0, _, parent⟩ := departs.groups _ _ row
      rw [parent]
      exact lone.parents pid g0 was0) ran

/-- The lone child's stages. -/
theorem lone_runStages_sig {s : KernelData} {tid : Tid} {task : Task} (lone : Lone s tid task)
    {stages : List Task.ExitStage} {clear : Option Bool} {ctx last : Context} {v : Unit}
    (departs : Departs s ctx.kernel) (sockets : OnlyVsockSockets ctx.kernel)
    (ran : (Exit.runStages tid stages clear).run ctx = .ok (v, last)) :
    SigStep tid ctx.kernel last.kernel ∧ Departs s last.kernel ∧ OnlyVsockSockets last.kernel := by
  unfold Exit.runStages at ran
  try dsimp only at ran
  obtain ⟨_, mid, looped, tail⟩ := run_bind_ok ran
  cases tail
  refine loop_kept (I := fun g => SigStep tid ctx.kernel g ∧ Departs s g ∧ OnlyVsockSockets g) _ _
    (fun due _ c l v inv body => ?_) ⟨.refl _ _, departs, sockets⟩ looped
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
      have step := lone_advance_sig lone
        (ctx := { c with kernel := { c.kernel with current := some tid } })
        (inv.2.1.trans selected) (fun id sock g => inv.2.2 id sock g) rfl got exiting advanced
      obtain ⟨⟨reached, _⟩, socks⟩ := lone.stage
        (ctx := { c with kernel := { c.kernel with current := some tid } })
        (inv.2.1.trans selected) (fun id sock g => inv.2.2 id sock g) rfl got exiting advanced
      exact ⟨(inv.1.congr_right (u' := { c.kernel with current := some tid }) rfl rfl).trans step,
        reached, socks⟩
    · cases body; exact inv
  · cases body; exact inv

/-- Committing a group exit: the frame part, and the range part for a status in range. -/
theorem commit_sig {owner : Tid} {ctx last : Context} {pid : ProcessId} {status : ExitStatus}
    {members : List (Tid × Task)}
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run
      ctx = .ok (members, last)) :
    SigCore owner ctx.kernel last.kernel ∧
      (Contracts.Attempt.StatusRange status → Ranged ctx.kernel → Ranged last.kernel) := by
  rw [Files.commit_group_eq] at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  cases chosen : ctx.kernel.process? pid with
  | none => rw [chosen] at ran; contradiction
  | some group =>
    rw [chosen] at ran
    cases ran
    have mem : ∀ m ∈ ctx.kernel.threadsInOrder pid, m.2.process = pid := by
      rintro ⟨a, b⟩ m
      unfold KernelData.threadsInOrder at m
      obtain ⟨_, grouped⟩ := List.mem_filter.mp (List.mem_mergeSort.mp m)
      simpa using grouped
    have req : group.groupExit = none ∨ group.groupExit = some (group.groupExit.getD status) := by
      cases h : group.groupExit <;> simp
    have shape := startGroup_shape (owner := owner) ctx.kernel
      {ctx.kernel with pendingExecs := (ctx.kernel.pendingExecs.filter
        (fun t _ => !Option.any (fun x => x.process == pid) (ctx.kernel.task? t)))}
      pid group (group.groupExit.getD status)
      (fun k (x : Tid × Task) => Exit.beginThread k x.fst x.snd (group.groupExit.getD status) false)
      (fun _ _ _ => rfl) rfl rfl chosen req _ mem
    dsimp only
    refine ⟨shape.1.congr_right rfl rfl, fun range r => (shape.2 ?_ r).congr rfl rfl⟩
    cases h : group.groupExit with
    | none => exact range
    | some st => exact r.group pid group st chosen h

/-- `Exit.group` by the lone child `tid`, from a kernel with the base's tables. -/
theorem lone_group_sig {s : KernelData} {tid : Tid} {task : Task} (lone : Lone s tid task)
    {status : BitVec 32} {ctx last : Context} {out : Outcome}
    (start : Quiet s ctx.kernel) (sockets : OnlyVsockSockets ctx.kernel)
    (current : ctx.kernel.current = some tid)
    (ran : (Exit.group status).run ctx = .ok (out, last)) :
    SigStep tid ctx.kernel last.kernel := by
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
  | ok _ =>
    simp only [allowed, liftRequire] at checked
    cases checked
    obtain ⟨members, c4, committed, ran⟩ := run_bind_ok ran
    obtain ⟨memEq, departs⟩ := Departs.commitGroup committed
    obtain ⟨commitCore, commitRanged⟩ := commit_sig (owner := tid) committed
    have codeRange : Contracts.Attempt.StatusRange (.exited (status.setWidth 8).toNat) :=
      (status.setWidth 8).isLt
    have copied := (Files.commit_group_frame committed).2
    have socks4 : OnlyVsockSockets c4.kernel := fun id sock got =>
      sockets id sock (by simpa only [KernelData.socket?, copied.sockets] using got)
    have reached4 : Departs s c4.kernel := (Departs.of_quiet start).trans departs
    -- the rest of the body, from the committed kernel `c4`
    suffices rest : SigStep tid c4.kernel last.kernel from
      .ofCore (commitCore.trans rest.core) (fun r => rest.ranged (commitRanged codeRange r))
    have ran := run_unless ran
    obtain ⟨yield, c5, asked, ran⟩ := run_bind_ok ran
    have same5 := Reads.yieldChoice asked
    split at ran
    · obtain ⟨_, c6, set, tail⟩ := run_bind_ok ran
      cases set
      cases tail
      rw [← same5]
      exact SigStep.unselect _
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
          Departs s c.kernel → OnlyVsockSockets c.kernel → c.kernel = c4.kernel →
          (∀ x r, (x.fst != tid && members.any fun m => m.fst == x.fst) = false →
            f x r = pure (ForInStep.yield PUnit.unit)) →
          (do
            Exit.runStages tid [.cleanup, .release, .notify] clear
            forIn c5.kernel.tasks.toList PUnit.unit f
            pure Outcome.exits).run c = .ok (o, l) →
          SigStep tid c4.kernel l.kernel := by
        intro clear f c l o reached socks same idle body
        obtain ⟨_, c7, staged, body⟩ := run_bind_ok body
        obtain ⟨arrived, _⟩ := lone_runStages_sig lone reached socks staged
        obtain ⟨_, c8, looped, tail⟩ := run_bind_ok body
        cases tail
        rw [← same]
        refine loop_kept (I := fun g => SigStep tid c.kernel g) _ _
          (fun x mem c l v inv step => ?_) arrived looped
        rw [idle x ⟨⟩ (others x mem)] at step
        cases step
        exact inv
      have same64 : c6.kernel = c4.kernel := by rw [same6, same5]
      -- lean-x86: the last holder is read as a `LastHolderChoice` (its admission check
      -- is part of the read), so the stages run with no further split.
      obtain ⟨holder, admitted⟩ := choice
      try dsimp only at ran
      exact finish reached6 socks6 same64
        (fun x r off => by simp only [off, Bool.false_eq_true, ↓reduceIte]) ran

/-- `exit_group` (231) by the lone child `owner`. -/
theorem handler_231_sig {owner : Tid} {k : KernelData} {raw : RawArguments} {answers cpu r} {task : Task}
    (selected : k.current = some owner) (lone : Lone k owner task) (sockets : OnlyVsockSockets k)
    (ran : Syscalls.execute k 231 raw answers cpu = .ok r) : SigStep owner k r.kernel :=
  sig_dispatch (handler := fun raw => growingStacks (ExitGroup.execute (raw.arg1.setWidth 32))) rfl
    (fun body => retry_exit (P := fun g => Quiet k g ∧ OnlyVsockSockets g)
      (Q := fun _ g => SigStep owner k g)
      (fun g id start count permissions kind held =>
        ⟨held.1.trans (Quiet.grow g id start count permissions kind), fun sid sock got =>
          held.2 sid sock ((privconst% ProvableZdr.Gate.Proof.Machine.ChildCaseSteps
            ProvableZdr.Gate.Proof.ChildCases.grow_socket) g id start count permissions kind sid ▸ got)⟩)
      (fun {c l v} held stage =>
        (SigStep.of_tables held.1.tasks held.1.processes).trans
          (lone_group_sig lone held.1 held.2 (held.1.current.trans selected) stage))
      ⟨.refl _, sockets⟩ body)
    ran

/-- `exit_group` (231) at a reached reply: PID 1 never issues it, so the caller is the lone child
(`ChildCases.loneChild`), and the sockets are AF_VSOCK (`mi.sockets`). -/
theorem exit_group_sig {h s w answers t r} (inv : Invariant installed h s w)
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external t)
    (number : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    SigStep t s.external r.kernel := by
  obtain ⟨current, found, phase⟩ := pendingSyscall_lookup call
  have child : t ≠ Spec.Gate.pid1 := by
    rintro rfl
    obtain ⟨pc, _, registers⟩ := mi.pid1Ctx.pending found phase
    have listed := registers.1.allowed
    rw [number] at listed
    exact absurd listed (by decide)
  rw [number] at ran
  exact handler_231_sig current (ChildCases.loneChild inv mi found child) mi.sockets ran

end ProvableZdr.Gate.Proof.KfSigkill
