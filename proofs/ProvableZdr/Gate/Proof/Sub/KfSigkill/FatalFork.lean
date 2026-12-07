import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalWindows
import ProvableZdr.Gate.Proof.Machine.Extra.ForkBirth
import ProvableZdr.Gate.Contracts.Launch.ForkCallOrigin
import ProvableZdr.Gate.Proof.Machine.Extra.KernelStop
import ProvableZdr.Gate.Contracts.Coverage.MachineFields

/-! # The forked child starts fresh (`ForkFresh`)

The fork edge of the attempt is a reply to PID 1's pending `fork`: PID 1 never blocks in `fork`
(KernelStop's `ParentWaitArgs`, as in the parent's `pid1_noBlockedKill`). The reply's handler makes
the child with an empty queue, its group with an empty queue and no status, and no exit work
(`fork_handler_signal_state`); completing PID 1's call updates PID 1's row only
(`ChildTrack.fork_return_rows`). The walk is that of `ChildTrack.forkCopies_quiet_of_reply`. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- PID 1 never blocks in `fork` (57). -/
theorem pid1_noBlockedFork {h : List Edge} {s : KernelState} (stop : Extra.KernelStop h s)
    (ctx : Coverage.Pid1Ctx s) :
    ∀ t e w, s.external.task? pid1 = some t → t.phase = .blocked e w →
      (Engine.syscallNumber e.context).toNat ≠ 57 := by
  intro t e w found phase bad
  by_cases isSend : ∃ it, w = .socket (.vsock (.send it))
  · obtain ⟨it, rfl⟩ := isSend
    have one := ctx.blocked_send_number found phase
    omega
  have args := stop.pid1WaitArgs found phase
  have nr : Engine.syscallNumber e.context = 57 := BitVec.eq_of_toNat_eq bad
  cases w <;> simp_all [Extra.KernelStop.ParentWaitArgs]
  all_goals repeat' first | split at args | contradiction | simp_all

/-- The child of PID 1's accepted fork reply has no status, no exit work and empty queues. -/
theorem fork_good_for {conditions : ExitConditions} {h : List Edge} {s : KernelState} {w : Cursor} {u : KernelState} {es} {answers}
    {tid : Tid} {args} (inv : Invariant installed h s w) (mi : MachineInv s)
    {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 57)
    (step : Engine.step P s (.reply answers) = .next u es)
    (observed : (Edge.mk s (.reply answers) u es).call = some ⟨pid1, 57, args, some (Int.ofNat tid.val)⟩) :
    Good conditions tid u.external := by
  obtain ⟨v, last, returned, raw, seen, bounds, finalKernel⟩ :=
    Extra.ChildTrack.fork_return_rows inv mi pending nr step
  have signed : v.toInt = Int.ofNat tid.val :=
    Option.some.inj (congrArg Call.result (Option.some.inj (seen.symm.trans observed)))
  rw [signed] at bounds
  rcases bounds with negative | ⟨pos, small⟩
  · exact (Int.not_lt.mpr (Int.natCast_nonneg _) negative).elim
  have lo : 1 < tid.val := Int.ofNat_lt.mp pos
  have hi : tid.val < pidMaxLimit := Int.ofNat_lt.mp small
  have other : tid ≠ pid1 := fun equal => by
    have := congrArg Tid.val equal; change tid.val = 1 at this; omega
  obtain ⟨rest, answer, fresh⟩ := fork_answer_of_positive call.selected
    (by rw [signed]; exact Int.ofNat_lt.mpr (Nat.zero_lt_of_lt lo)) raw
  rw [signed] at answer fresh
  have value : v = BitVec.ofNat 64 tid.val := by simpa using congrArg (BitVec.ofInt 64) signed
  rw [answer, value] at raw
  obtain ⟨p, entry, group, space, table, fs, task, phase, proc, vm, ft, cwd, spec⟩ :=
    fork_success_lookups raw
  obtain ⟨sel, found, issued⟩ := pendingSyscall_lookup call
  have taskAt : s.external.currentTask? = some call.task := by
    simp [KernelData.currentTask?, sel, found]
  cases Option.some.inj (task.symm.trans taskAt)
  cases Task.Phase.syscall.inj (phase.symm.trans issued)
  have signals := fork_handler_signal_state sel taskAt issued proc vm ft cwd spec tid.val lo hi fresh
    rest (Engine.cpuInfo P) raw
  obtain ⟨⟨clearT, clearP⟩, _, _, unmarked, noWork⟩ := signals
  change (last.kernel.task? tid).any _ = true at clearT
  change (last.kernel.process? tid.toProcessId).any _ = true at clearP
  change (last.kernel.process? tid.toProcessId).any _ = false at unmarked
  change (last.kernel.task? tid).any _ = false at noWork
  have taskU : u.external.task? tid = last.kernel.task? tid := by
    rw [finalKernel, task?_setTask]
    simp [Ne.symm other]
  have procU : u.external.process? tid.toProcessId = last.kernel.process? tid.toProcessId := by
    rw [finalKernel]; rfl
  have noStatus : ∀ g, last.kernel.process? tid.toProcessId = some g →
      g.groupExit = none ∧ g.leaderExitStatus = none := by
    intro g hg
    rw [hg] at unmarked
    simp only [Option.any_some, Bool.or_eq_false_iff, Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none] at unmarked
    exact unmarked
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g st hg ex
    rw [procU] at hg
    rw [(noStatus g hg).1] at ex
    cases ex
  · intro g st hg ex
    rw [procU] at hg
    rw [(noStatus g hg).2] at ex
    cases ex
  · intro t wk ht ex
    rw [taskU] at ht
    rw [ht] at noWork
    simp only [Option.any_some, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at noWork
    rw [noWork] at ex
    cases ex
  · intro t ht i mem
    rw [taskU] at ht
    rw [ht] at clearT
    simp only [Option.any_some, Bool.and_eq_true] at clearT
    obtain ⟨⟨⟨empty, _⟩, _⟩, _⟩ := clearT
    rw [List.isEmpty_iff.mp empty] at mem
    cases mem
  · intro g hg i mem
    rw [procU] at hg
    rw [hg] at clearP
    simp only [Option.any_some] at clearP
    rw [List.isEmpty_iff.mp clearP] at mem
    cases mem
  · intro g st hg ex
    rw [procU] at hg
    rw [(noStatus g hg).2] at ex
    cases ex

/-- `ForkFresh`. -/
theorem forkFreshFor (conditions : ExitConditions) :
    AtForkSrc fun _ _ tid _ _ fork _ => Good conditions tid fork.after.external := by
  intro h s w idx q tid status prior fork suffix c inv src index emitted child pipe split call who nr
    result
  obtain ⟨lo, _, _⟩ := (inv.endpoint.refined.attempts.processes idx q index).child tid child
  obtain ⟨base, rest, hist, _, _, _⟩ := site inv index split call who nr result (by omega)
  obtain ⟨⟨v, invX⟩, srcX, step⟩ := facts_at inv src hist
  have mi := srcX.machine
  rcases fork_observation_origin call who nr with
    ⟨answers, turn, ref, found, num⟩ | ⟨answers, t, entry, wt, turn, found, phase, num⟩
  · have n : Engine.syscallNumber ref.entry.context = 57 := BitVec.eq_of_toNat_eq num
    obtain ⟨sb, d, sa, evs⟩ := fork
    simp only at turn
    subst turn
    obtain ⟨tid', nr', args, res⟩ := c
    simp only at who nr result
    subst who nr result
    exact fork_good_for invX mi found n step call
  · exact (pid1_noBlockedFork srcX.extra.stop mi.pid1Ctx t entry wt found phase num).elim

theorem forkFresh : ForkFresh := forkFreshFor (False : Prop)

end ProvableZdr.Gate.Proof.KfSigkill
