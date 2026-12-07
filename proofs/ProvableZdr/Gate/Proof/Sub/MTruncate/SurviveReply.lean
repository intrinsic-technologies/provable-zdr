import ProvableZdr.Gate.Proof.Sub.MTruncate.SurviveTransfer
import ProvableZdr.Gate.Proof.Sub.MTruncate.SurviveCalls
import ProvableZdr.Gate.Proof.Sub.MTruncate.SurviveExec
import ProvableZdr.Gate.Proof.Sub.MTruncate.SurviveWait
import ProvableZdr.Gate.Proof.Machine.ForkRows

/-! Process survival across a reply.

`KernelFrame.reply` splits a reply into a syscall completion, an exit stage and a clone start.
A syscall's handler keeps the child's process for every number of the census except PID 1's
`wait4`, which may reap it (`reply_wait`). The completion after the handler keeps the process
rows (`Completion.rows`). An exit stage keeps every process under `ExitFacts`; a clone start
keeps the rows. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate.Survive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- The edge is PID 1's `wait4` and records a negative value or the child's PID. -/
def WaitRecords (e : Edge) (kid : Tid) : Prop :=
  ∃ (c : Call) (n : Int), e.call = some c ∧ c.tid = pid1 ∧ c.nr = 61 ∧ c.result = some n ∧
    (n < 0 ∨ n = Int.ofNat kid.val)

private theorem catalog : ∀ n ∈ childReplyNumbers,
    n ∈ [2,3,8,9,10,11,12,33,34,42,117,119,218,230,293,302,318] ∨ n ∈ [0,1,19,20] ∨ n = 16 ∨
      n = 41 ∨ n = 57 ∨ n = 59 ∨ n = 61 ∨ n = 62 ∨ n = 158 ∨ n = 228 ∨ n = 231 := by decide

/-- A fork keeps every process: it returns early or inserts the child's group. -/
theorem fork {s : KernelState} {tid answers r} {q : ProcessId} (mi : MachineInv s) (m : Present q s.external)
    (call : KernelData.PendingSyscall s.external tid) (number : Engine.syscallNumber call.entry.context = 57)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Present q r.kernel := by
  have frame := (ForkRows.pending mi call number ran).1
  revert frame
  generalize r.kernel = u
  intro frame
  cases frame with
  | unchanged => exact m
  | allocated _ _ _ _ rows =>
    show q ∈ u.processes
    rw [rows.groups]
    exact Std.TreeMap.mem_insert.mpr (.inr m)

/-- A reply keeps the child's process, or it is PID 1's `wait4` recording a negative value or the
child's PID. -/
theorem replyEdge {h s w u es answers} {kid : Tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (empty : InitActionsEmpty s.external) (m : Present kid.toProcessId s.external)
    (small : kid.val < pidMaxLimit) (step : Engine.step P s (.reply answers) = .next u es) :
    Present kid.toProcessId u.external ∨ WaitRecords ⟨s, .reply answers, u, es⟩ kid := by
  obtain ⟨_, old⟩ := mi.procs
  cases KernelFrame.reply mi step with
  | @syscall tid call r pending ran done_ allowed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ after =>
    have rows := after.rows
    rcases catalog _ allowed with sc | io | ioctl | socket | fork_ | exec | wait | kill | arch | clock | group
    · exact .inl (Keeps.of_rows rows _ (Survive.simple m mi.sockets sc ran))
    · exact .inl (Keeps.of_rows rows _ (IO.transfer m
        ⟨MaskSteps.Rows.of_fields mi.masks, Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions⟩
        mi.sockets (ChildCases.callerTargets mi call) io ran))
    · have n : Engine.syscallNumber call.entry.context = 16 := BitVec.eq_of_toNat_eq ioctl
      exact .inl (Keeps.of_rows rows _ (Survive.ioctl m (ChildCases.ioctlSite mi call n) (n ▸ ran)))
    · have n : Engine.syscallNumber call.entry.context = 41 := BitVec.eq_of_toNat_eq socket
      exact .inl (Keeps.of_rows rows _ (Survive.socket m (n ▸ ran)))
    · exact .inl (Keeps.of_rows rows _ (fork mi m call (BitVec.eq_of_toNat_eq fork_) ran))
    · exact .inl (Keeps.of_rows rows _ (execve inv mi m call (BitVec.eq_of_toNat_eq exec) ran))
    · exact reply_wait inv mi m small call pending (BitVec.eq_of_toNat_eq wait) ran done_ rows
    · have parent : tid = pid1 := by
        refine Classical.byContradiction fun child => ?_
        have listed := mi.childCalls.pending_number child call
        rw [kill] at listed
        exact absurd listed (by decide)
      subst tid
      have n : Engine.syscallNumber call.entry.context = 62 := BitVec.eq_of_toNat_eq kill
      exact .inl (Keeps.of_rows rows _ (Survive.kill inv mi m call kill (n ▸ ran)))
    · exact .inl (Keeps.of_rows rows _ (Survive.arch mi m call (BitVec.eq_of_toNat_eq arch) ran))
    · have n : Engine.syscallNumber call.entry.context = 228 := BitVec.eq_of_toNat_eq clock
      exact .inl (Keeps.of_rows rows _ (Survive.clock m (n ▸ ran)))
    · exact .inl (Keeps.of_rows rows _ (exitGroup inv mi m empty call (BitVec.eq_of_toNat_eq group) ran))
  | @exit tid task work r current found phase ran done_ _ _ _ _ _ _ _ =>
    have child : tid ≠ pid1 := by
      rintro rfl
      obtain ⟨t, init, _, alive, _⟩ := mi.pid1.pid1Process.task
      cases Option.some.inj (init.symm.trans found)
      simp [Task.exitWork, phase] at alive
    have facts : ExitFacts s.external := by
      refine ⟨old.parents, old.initParent, fun t got => ?_, empty⟩
      obtain ⟨t0, f0, p0, _⟩ := mi.pid1.pid1Process.task
      obtain rfl := Option.some.inj (f0.symm.trans got)
      exact p0
    exact .inl (Survive.reply m facts old.waits mi.sockets current found child
      (ChildCases.childApart mi found child).1 ran done_)
  | @start tid task ctx addr r current found phase ran done_ _ _ _ _ _ _ _ rows =>
    exact .inl (Keeps.of_rows rows _ m)

end ProvableZdr.Gate.Proof.Sub.MTruncate.Survive
