import ProvableZdr.Gate.Proof.Machine.Extra.ChildCredentials
import ProvableZdr.Gate.Proof.Machine.Extra.ChildDelivery
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafe
import ProvableZdr.Gate.Contracts.Wire.SendPacketLoop

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

private def Ordinary (a : SysM (BitVec 64)) : Prop :=
  ∀ ctx last v, a.run ctx = .ok (v,last) → Errno.restartCode? v = none

private theorem ordinaryPure (v : BitVec 64) (ok : Errno.restartCode? v = none) :
    Ordinary (pure v) := by rintro _ _ _ ⟨⟩; exact ok

private theorem reject (stop : Stop) : Ordinary (throw stop) := by rintro _ _ _ ⟨⟩

private theorem branch (cond : Prop) [Decidable cond] (a b : SysM (BitVec 64))
    (left : Ordinary a) (right : Ordinary b) : Ordinary (if cond then a else b) := by
  split <;> assumption

private theorem follows {α : Type} (a : SysM α) (f : α → SysM (BitVec 64))
    (rest : ∀ x, Ordinary (f x)) : Ordinary (a >>= f) := by
  intro c last v ok
  obtain ⟨x, mid, _, more⟩ := run_bind_ok ok
  exact rest x mid last v more

private theorem allocation {allowed : List Errno}
    (valid : ∀ e ∈ allowed, Errno.restartCode? e.result = none) (f : Option Errno → SysM (BitVec 64))
    (rest : Ordinary (f none)) (error : ∀ e, f (some e) = pure e.result) :
    Ordinary (readErrorAnswer? allowed >>= f) := by
  intro ctx last v ok
  obtain ⟨opt, mid, read, more⟩ := run_bind_ok ok
  rcases Contracts.Wire.error_answer_cases ctx allowed with ⟨_,_,r⟩ | ⟨err,_,mem,_,r⟩ | ⟨_,_,r⟩
  · cases read.symm.trans r
    exact rest _ _ _ more
  · cases read.symm.trans r
    rw [error] at more
    exact ordinaryPure _ (valid err mem) _ _ _ more
  · cases read.symm.trans r

set_option maxHeartbeats 800000 in
private theorem credentialValue (kind : Setresid.Kind) (raw : RawArguments) :
    Ordinary (Setresid.execute kind raw) := by
  unfold Setresid.execute
  cases kind <;> dsimp only <;> repeat' first
    | (with_reducible apply ordinaryPure; decide)
    | with_reducible apply reject
    | with_reducible apply branch
    | (with_reducible apply follows getCurrentTask; intro x)
    | (with_reducible apply follows (get : SysM Context); intro x)
    | (with_reducible apply follows (modifyCurrentTask _); intro x)
    | (with_reducible apply follows (throw _ : SysM Unit); intro x)
    | (with_reducible apply follows (Recorded.require _ _); intro x)
    | (with_reducible apply follows getProcess; intro x)
    | (with_reducible apply follows getCurrent; intro x)
    | (with_reducible apply follows peekError?; intro x)
    | split
    | dsimp only

  all_goals
    apply allocation
    · intro e mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      first | (rcases mem with rfl | rfl <;> decide) | (subst e; decide)
    · apply follows
      intro _
      exact ordinaryPure _ (by decide)
    · intro e
      rfl

/-- Returning either credential syscall reinstalls the child's saved entry with
its original signal queues. Delivery may begin child exit when SIGKILL is pending. -/
private theorem credentialCompletion {h s tid r answers} (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (kind : Setresid.Kind) (ran : Syscalls.execute s.external (ChildTrack.setresNumber kind)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Quiet.SafeResult (Engine.completeSyscall P s tid r) := by
  have which : catalog.lookup (ChildTrack.setresNumber kind) =
      some (Handler.returning (Setresid.execute kind)) := by cases kind <;> rfl
  obtain ⟨v, last, _, _, body, out, _, _⟩ := Files.dispatch_return which ran
  have normal := credentialValue kind _ _ _ _ body
  obtain ⟨_, _, effect⟩ := ChildTrack.credentials_dispatch kind src.machine.pid1.noKvm call ran
  obtain ⟨cur, found, phase⟩ := pendingSyscall_lookup call
  obtain ⟨_, facts⟩ := src.machine.procs
  obtain ⟨proc, group⟩ := Procs.row_process facts.tasks found
  have other : call.task.process ≠ .namespaceInit := by
    rw [facts.leaders _ _ found]
    exact fun eq => child (congrArg ProcessId.leaderTid eq)
  have ⟨parent, pFound, pId, _⟩ := src.machine.pid1.pid1Process.task
  have keep : ∃ t, r.kernel.task? tid = some t ∧ t.phase = .syscall call.entry ∧
      t.process = call.task.process ∧ t.rseqNotify = call.task.rseqNotify ∧
      t.pendingSignals = call.task.pendingSignals ∧ r.kernel.current = some tid ∧
      r.kernel.process? t.process = some proc ∧ r.kernel.task? pid1 = some parent := by
    rcases effect with same | ⟨creds, same⟩
    · rw [same]
      exact ⟨call.task, found, phase, rfl, rfl, rfl, cur, group, pFound⟩
    · rw [same]
      exact ⟨{call.task with credentials := creds}, by simp [task?_setTask], phase, rfl, rfl, rfl,
        cur, group, by simpa only [task?_setTask, ite_eq_right child] using pFound⟩
  obtain ⟨t, atT, ph, owner, refresh, queue, curR, groupR, peerR⟩ := keep
  obtain ⟨next, pending, task, _⟩ := pendingSyscall?_of curR atT ph
  simp only [Engine.completeSyscall, Rseq.guardTransition, Quiet.areasKept_of_source src.machine.childCalls.rseq,
    ite_true, out, normal, Option.isSome_none, Bool.false_eq_true, ite_false, pending]
  let ret := Engine.resumeSyscall {s with external := r.kernel} next (Engine.returnFromSyscall next.entry v)
  let resumed := {next.task with phase := .user}
  have row : ret.external.task? tid = some resumed := by simp [ret,resumed,Engine.resumeSyscall,task?_setTask]
  have peerRow : ret.external.task? pid1 = some parent := by
    simpa only [ret, Engine.resumeSyscall, task?_setTask, ite_eq_right child] using peerR
  change Quiet.SafeResult (Engine.deliverSignals P ret tid r.events)
  apply childDelivery row (proc := proc)
  · change r.kernel.process? next.task.process = some proc
    simpa only [task] using groupR
  · change next.task.rseqNotify = false
    exact task ▸ refresh.trans (src.extra.prefixRest.noNotify _ _ found)
  · change next.task.process ≠ _
    rwa [task, owner]
  · rw [peerRow]
    exact congrArg some pId
  · exact src.machine.defaultActions _ _ group
  · intro i queued
    apply src.extra.stop.signals tid call.task proc found group
    exact queued.imp (fun inside => by simpa only [resumed, task, queue] using inside) id

/-- The parent call table excludes both setresid numbers, so the returning
credential handler belongs to the pre-exec child. -/
theorem credentials_reply_safe {h s tid r answers} (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid)
    (number : Engine.syscallNumber call.entry.context = 117 ∨
      Engine.syscallNumber call.entry.context = 119)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Quiet.SafeResult (Engine.completeSyscall P s tid r) := by
  have child : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
    obtain ⟨_, _, regs, _⟩ := src.machine.pid1Ctx.pending found phase
    have allowed := regs.allowed
    rcases number with user | group
    · rw [user] at allowed
      exact (by decide : (117 : Nat) ∉ _) allowed
    · rw [group] at allowed
      exact (by decide : (119 : Nat) ∉ _) allowed
  rcases number with user | group
  · exact credentialCompletion src call child .user (user ▸ ran)
  · exact credentialCompletion src call child .group (group ▸ ran)

end ProvableZdr.Gate.Proof.Extra.KernelStop
