import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillKill
import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillIO
import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillExec
import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillFork
import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillSimple
import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillStart
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigExit
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ExecLive
import ProvableZdr.Gate.Proof.Sub.KfFields.CredentialHistory
import ProvableZdr.Gate.Proof.Machine.Fields.Pid1

/-! # `KillStep` on reply edges (`reply_killStep`)

The reply's branches (`Coverage.reply_cases`):
* a notification: impossible, no child is notifying (`Procs.Facts.noNotification`);
* a handler: `KillAt` through every permitted handler but `exit_group` (`handler_killAt`), then
  completion (`completeSyscall_killKeep`, delivery under `DeliveryReady`, `TaskLeaders` and
  `SigkillDfl` at the handler's kernel). PID 1's kill of the live child marks it (`kill_kill`), and
  completion keeps the mark;
* `exit_group` (231), issued by the child only: it ends in `.exits`, and an `.exits` completion
  leaves the caller absent or exiting (`completeSyscall_exits_kill`);
* an exit stage of the exiting task, which is the child: the same;
* the exec phase: impossible (`ChildCases.noExecPhase`);
* a start: `start_kill`.

Only a handler edge has a call; it is PID 1's kill exactly when the caller is PID 1 and the
number is 62. The handler's SIGKILL disposition is the hypothesis `dflHandler`, of exactly the
statement of `sigkillDfl_handler` (`DflHandler.lean`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk

set_option quotPrecheck false
local notation "KillCall" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.killCall

private theorem killCatalog : ∀ n ∈ childReplyNumbers,
    n ∈ [2,3,8,9,10,11,12,33,34,42,61,117,119,218,230,293,302,318] ∨
    n ∈ [0,1,19,20] ∨ n = 16 ∨ n = 41 ∨ n = 57 ∨ n = 59 ∨ n = 62 ∨ n = 158 ∨ n = 228 ∨ n = 231 := by
  decide

/-- Only PID 1 issues `fork` and `kill`. -/
private theorem parent_only {s : KernelState} (mi : MachineInv s) {t : Tid}
    (call : KernelData.PendingSyscall s.external t) {n : Nat}
    (number : (Engine.syscallNumber call.entry.context).toNat = n) (barred : n = 57 ∨ n = 62) :
    t = pid1 := by
  refine Classical.byContradiction (fun child => ?_)
  have listed := mi.childCalls.pending_number child call
  rw [number] at listed
  rcases barred with rfl | rfl <;> exact absurd listed (by decide)

/-- `KillAt` for the present child `tid` through every permitted handler but `exit_group`. -/
theorem handler_killAt {h s w answers t r} {tid : Tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (pid1Cred : ∀ call : KernelData.PendingSyscall s.external pid1, call.task.credentials = Credentials.initCred)
    (present : (s.external.task? tid).isSome = true) (other : tid ≠ pid1)
    (call : KernelData.PendingSyscall s.external t)
    (notExit : (Engine.syscallNumber call.entry.context).toNat ≠ 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    KillAt s.external tid r.kernel := by
  have old := KillAt.initial mi tid
  rcases killCatalog _ (nrIn_of_mi mi call) with simple | io | ioctl | socket | fork | exec | kill | arch | clock | group
  · exact simple_kill old mi.sockets simple ran
  · exact io_kill old (MaskSteps.Rows.of_fields mi.masks)
      (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) mi.sockets
      (ChildCases.callerTargets mi call) io ran
  · have n : Engine.syscallNumber call.entry.context = 16 := BitVec.eq_of_toNat_eq ioctl
    exact ioctl_kill old (ChildCases.ioctlSite mi call n) (n ▸ ran)
  · have n : Engine.syscallNumber call.entry.context = 41 := BitVec.eq_of_toNat_eq socket
    exact socket_kill old (n ▸ ran)
  · have parent := parent_only mi call fork (.inl rfl)
    subst parent
    have n : Engine.syscallNumber call.entry.context = 57 := BitVec.eq_of_toNat_eq fork
    obtain ⟨selected, _, _⟩ := pendingSyscall_lookup call
    exact fork_kill mi old present selected (n ▸ ran)
  · exact execve_kill inv mi old call (BitVec.eq_of_toNat_eq exec) ran
  · have parent := parent_only mi call kill (.inr rfl)
    subst parent
    have n : Engine.syscallNumber call.entry.context = 62 := BitVec.eq_of_toNat_eq kill
    exact (kill_kill inv mi old present other pid1Cred call kill (n ▸ ran)).1
  · exact arch_kill mi old call (BitVec.eq_of_toNat_eq arch) ran
  · have n : Engine.syscallNumber call.entry.context = 228 := BitVec.eq_of_toNat_eq clock
    exact clock_kill old (n ▸ ran)
  · exact (notExit group).elim

/-! ## Outcomes and callers -/

theorem group_exits (status : BitVec 32) : Yields .exits (Exit.group status) := by
  unfold Exit.group
  repeat' (try dsimp only) <;> first
    | with_reducible apply Yields.ret
    | with_reducible apply Yields.stop
    | with_reducible refine Yields.bind (fun _ => ?_)
    | split

/-- `exit_group` (231) ends in `.exits`. -/
theorem exit_group_exits {k : KernelData} {raw answers cpu r}
    (ran : Syscalls.execute k 231 raw answers cpu = .ok r) : r.outcome = .exits :=
  (dispatch_rel (R := fun _ => True) (post := fun out => out = .exits)
    (handler := fun raw => growingStacks (ExitGroup.execute (raw.arg1.setWidth 32))) rfl
    (fun run => ⟨trivial, retry_exit (P := fun _ => True) (Q := fun v _ => v = .exits)
      (fun _ _ _ _ _ _ _ => trivial) (fun _ body => group_exits _ body) trivial run⟩)
    (fun _ _ => trivial) ran).2

/-- An exit stage ends in `.exits`. -/
theorem stage_exits {k : KernelData} {answers cpu r} {work : Task.ExitWork}
    (ran : Syscalls.runOutcome k answers (Syscalls.advanceExit work) cpu = .ok r) : r.outcome = .exits := by
  obtain ⟨last, body, _⟩ := runOutcome_ok ran
  unfold Syscalls.advanceExit at body
  exact retry_exit (P := fun _ => True) (Q := fun v _ => v = .exits) (fun _ _ _ _ _ _ _ => trivial)
    (fun _ run => advance_exits work none run) trivial body

/-- Two present tasks other than PID 1 are the same (`ProcessDomain`). -/
theorem child_eq {s : KernelState} (mi : MachineInv s) {a b : Tid} (ha : a ≠ pid1)
    (pa : (s.external.task? a).isSome = true) (hb : b ≠ pid1) (pb : (s.external.task? b).isSome = true) :
    a = b := by
  obtain ⟨_, facts⟩ := mi.procs
  rcases facts.domain.task a (Std.TreeMap.mem_iff_isSome_getElem?.mpr pa) with e | ka
  · exact absurd e ha
  rcases facts.domain.task b (Std.TreeMap.mem_iff_isSome_getElem?.mpr pb) with e | kb
  · exact absurd e hb
  exact Option.some.inj (ka.trans kb.symm)

/-- A reply edge's call is the current task's pending call. -/
theorem reply_call {s u : KernelState} {answers es} {t : Tid} {call : KernelData.PendingSyscall s.external t}
    (cur : s.external.current = some t) (pending : s.external.pendingSyscall? t = some call) {c : Call}
    (hit : (Edge.mk s (.reply answers) u es).call = some c) :
    c.tid = t ∧ c.nr = (Engine.syscallNumber call.entry.context).toNat := by
  obtain ⟨ct, cnr, cargs, cres⟩ := c
  obtain ⟨ref, pend, nr, _, _⟩ := Contracts.Attempt.call_reply rfl hit
  dsimp only at ref pend nr ⊢
  obtain ⟨sel, _, _⟩ := pendingSyscall_lookup ref
  have same : ct = t := Option.some.inj (sel.symm.trans cur)
  subst same
  obtain rfl := Option.some.inj (pend.symm.trans pending)
  exact ⟨rfl, nr⟩

/-- A reply edge whose current task is not in a syscall has no call. -/
theorem reply_no_call {s u : KernelState} {answers es} {t : Tid} {task : Task}
    (cur : s.external.current = some t) (found : s.external.task? t = some task)
    (notSys : ∀ e, task.phase ≠ .syscall e) {c : Call}
    (hit : (Edge.mk s (.reply answers) u es).call = some c) : False := by
  obtain ⟨ct, cnr, cargs, cres⟩ := c
  obtain ⟨ref, _, _, _, _⟩ := Contracts.Attempt.call_reply rfl hit
  dsimp only at ref
  obtain ⟨sel, rt, ph⟩ := pendingSyscall_lookup ref
  have same : ct = t := Option.some.inj (sel.symm.trans cur)
  subst same
  obtain rfl := Option.some.inj (rt.symm.trans found)
  exact notSys _ ph

/-! ## The reply edge -/

theorem reply_killStep {h s w answers u es tid}
    (dflHandler : ∀ {s : KernelState} {tid : Tid} {answers r}, MachineInv s → SigkillDfl s.external →
      (call : KernelData.PendingSyscall s.external tid) →
      Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r → SigkillDfl r.kernel)
    (inv : Invariant installed h s w) (held : Held h s) (archive : ∀ e ∈ h, MachineInv e.before)
    (dfl : SigkillDfl s.external) (other : tid ≠ pid1) (present : (s.external.task? tid).isSome = true)
    (_gate : childExecutable s tid ≠ some 4)
    (step : Engine.step P s (.reply answers) = .next u es) : KillStep ⟨s,.reply answers,u,es⟩ tid := by
  have mi := held.1
  have pid1Cred : ∀ call : KernelData.PendingSyscall s.external pid1,
      call.task.credentials = Credentials.initCred :=
    fun call => Sub.KfFields.Pid1Credentials.of_prefix inv archive call
  rcases Coverage.reply_cases mi.seccomp step with ⟨_, _, notify, _⟩ | ⟨t, cur, branch⟩
  · obtain ⟨_, facts⟩ := mi.procs
    simp [KernelData.notifyParent, facts.noNotification] at notify
  rcases branch with ⟨call, r, pending, ran, completed⟩ | ⟨task, work, r, found, phase, ran, done_⟩ |
    ⟨task, r, found, phase, ran, done_⟩ | ⟨task, ctx, addr, result, found, phase, ran, done_⟩
  · by_cases group : (Engine.syscallNumber call.entry.context).toNat = 231
    · -- `exit_group`, by the child
      obtain ⟨_, callFound, callPhase⟩ := pendingSyscall_lookup call
      have n : Engine.syscallNumber call.entry.context = 231 := BitVec.eq_of_toNat_eq group
      have child : t ≠ pid1 := by
        rintro rfl
        obtain ⟨pc, _, registers⟩ := mi.pid1Ctx.pending callFound callPhase
        have listed := registers.1.allowed
        rw [n] at listed
        exact absurd listed (by decide)
      obtain rfl := child_eq mi child (by rw [callFound]; rfl) other present
      rw [n] at ran
      refine KillStep.of_keep (completeSyscall_exits_kill (exit_group_exits ran) completed)
        (killCall_of_caller (fun c hit => ?_))
      rw [(reply_call cur pending hit).1]
      exact child
    · -- every other handler
      have m := handler_killAt inv mi pid1Cred present other call group ran
      have kept := ChildCases.handlerKept inv mi pending ran
      have leaders := (Fields.Pid1.replyHandler inv mi call pending ran).leaders
      have tail : KillKeep r.kernel u.external tid :=
        completeSyscall_killKeep (base := r.kernel) ⟨KillKeep.refl _ _, m.row⟩ kept.1.2.1 leaders
          (dflHandler mi dfl call ran) kept.1.2.2 completed
      have keep := m.keep.trans tail
      refine ⟨keep.marked, keep.commit, fun hit alive => ?_⟩
      obtain ⟨c, callEq, who, nr, _⟩ := Contracts.Attempt.killCall_call hit
      obtain ⟨same, number⟩ := reply_call cur pending callEq
      have parent : t = pid1 := same.symm.trans who
      subst parent
      have kill : (Engine.syscallNumber call.entry.context).toNat = 62 := number.symm.trans nr
      have n : Engine.syscallNumber call.entry.context = 62 := BitVec.eq_of_toNat_eq kill
      exact tail.marked ((kill_kill inv mi (KillAt.initial mi tid) present other pid1Cred call kill
        (n ▸ ran)).2 (killAlive_of_alive alive))
  · -- an exit stage of the exiting task, the child
    have child : t ≠ pid1 := by
      rintro rfl
      obtain ⟨t0, init, _, alive, _⟩ := mi.pid1.pid1Process.task
      cases Option.some.inj (init.symm.trans found)
      simp [Task.exitWork, phase] at alive
    obtain rfl := child_eq mi child (by rw [found]; rfl) other present
    exact KillStep.of_keep (completeSyscall_exits_kill (stage_exits ran) done_)
      (killCall_of_caller (fun c hit =>
        (reply_no_call cur found (fun e => by rw [phase]; simp) hit).elim))
  · exact (ChildCases.noExecPhase mi found phase).elim
  · exact KillStep.of_keep (start_kill mi dfl found phase ran done_)
      (killCall_of_caller (fun c hit =>
        (reply_no_call cur found (fun e => by rw [phase]; simp) hit).elim))

end ProvableZdr.Gate.Proof.KfSigkill
