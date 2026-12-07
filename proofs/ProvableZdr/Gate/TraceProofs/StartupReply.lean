import ProvableZdr.Gate.TraceProofs.Replay
import LinuxUserProofs.VM.ArchPrctl
import LinuxUserProofs.VM.SetTidAddress

/-! Replay musl's thread setup directly on the saved syscall entry. -/

namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUser.Syscalls

private abbrev nr (e : SyscallEntry) := e.context.get .rax &&& 0xffffffff
private abbrev args (e : SyscallEntry) := Engine.syscallArguments e.context

/-- Select the Linux return path from the call number, option and numeric base. -/
inductive StartupCall (e : SyscallEntry) where
  | setTid (number : nr e = SetTidAddress.number)
  | setFS (number : nr e = ArchPrctl.number)
      (option : (args e).arg1.setWidth 32 = ArchPrctl.ARCH_SET_FS)
      (valid : (args e).arg2.toNat < Syscalls.Memory.Range.taskSize)
  | refusedFS (number : nr e = ArchPrctl.number)
      (option : (args e).arg1.setWidth 32 = ArchPrctl.ARCH_SET_FS)
      (bound : Syscalls.Memory.Range.taskSize ≤ (args e).arg2.toNat)

namespace StartupCall

def value {e} (tid : Tid) : StartupCall e → BitVec 64
  | .setTid _ => BitVec.ofNat 64 tid.val
  | .setFS .. => 0
  | .refusedFS .. => Errno.EPERM.result

def entry {e} : StartupCall e → SyscallEntry
  | .setFS .. => withFS e (args e).arg2
  | _ => e

def task {e} (t : Task) : StartupCall e → Task
  | .setTid _ => {t with clearChildTid := (args e).arg1}
  | .setFS .. => {t with phase := .syscall (withFS e (args e).arg2)}
  | .refusedFS .. => t

def kernel {e} (k : KernelData) (tid : Tid) (t : Task) (call : StartupCall e) : KernelData :=
  match call with
  | .refusedFS .. => k
  | _ => k.setTask tid (call.task t)

/-- Can be established separately on each side. The parent may have been the last task in
user mode. The two saved entries, including their return points, identify the child call. -/
structure Pending (s : KernelState) (tid : Tid) (t : Task) (e : SyscallEntry) : Prop where
  current : s.external.current = some tid
  found : s.external.task? tid = some t
  phase : t.phase = .syscall e
  filters : t.seccompFilters = []
  quiet : t.signalPending = false
  refresh : t.rseqNotify = false
  kvm : NoKvm s.external

theorem execute {s tid t e} (site : Pending s tid t e) (call : StartupCall e) (ans : List Answer) :
    Syscalls.execute s.external (nr e) (args e) ans profileCpu =
      if ans = [] then .ok ⟨.returns (call.value tid), call.kernel s.external tid t, []⟩
      else .error (.input .extra) := by
  cases call with
  | setTid number =>
    rw [number]
    exact setTidAddress_exact _ _ _ _ _ site.current site.found site.kvm
  | setFS number option valid =>
    rw [number]
    exact archPrctl_setFS_exact _ _ _ _ _ _ site.current site.found site.phase option valid site.kvm
  | refusedFS number option bound =>
    rw [number]
    exact archPrctl_setFS_eperm_exact _ _ _ option bound site.kvm
      (by simp [KernelData.currentTask?, site.current, site.found])

def after {e} (call : StartupCall e) (s : KernelState) (tid : Tid) (t : Task) : KernelState :=
  returned s call.entry (call.value tid)
    ((call.kernel s.external tid t).setTask tid {call.task t with phase := .user})

/-- An accepted joint reply determines the entire solo answer packet, including the EPERM case. -/
private theorem step_of_normal {s tid t e} (site : Pending s tid t e) (call : StartupCall e) (normal : Errno.restartCode? (call.value tid) = none)
    (ans : List Answer) :
    Engine.step P s (.reply ans) =
      if ans = [] then .next (call.after s tid t) [] else .reject := by
  have body := execute site call ans
  split
  next empty =>
    rw [ite_eq_left empty] at body
    let k := call.kernel s.external tid t
    have found : k.task? tid = some (call.task t) := by
      cases call <;> simp [k, kernel, task, task?_setTask, site.found]
    apply engine_reply_returns s tid t (call.task t) e call.entry ans
      ⟨.returns (call.value tid), k, []⟩ (call.value tid) site.current site.found site.phase site.filters body rfl
    · exact normal
    · cases call <;> exact site.current
    · exact found
    · cases call <;> first | exact site.phase | rfl
    · cases call <;> exact site.quiet
    · cases call <;> exact site.refresh
    · apply areasKept_of_memory <;> cases call <;> rfl
  next extra =>
    rw [ite_eq_right extra] at body
    obtain ⟨ref, pending, taskEq, entryEq⟩ := pendingSyscall?_of site.current site.found site.phase
    simp only [Engine.step, site.current, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
      ite_false, pending, Engine.replySyscall, Engine.seccompVerdict, taskEq, site.filters, entryEq,
      syscallNumber_eq]
    exact congrArg (fun r => match r with
      | .error stop => Step.Result.ofStop (.syscall (nr e).toNat) stop
      | .ok result => Engine.completeSyscall P s tid result) body

private theorem normal_of_bounded {e tid} (call : StartupCall e) (bounded : tid.val ≤ pidMaxLimit) :
    Errno.restartCode? (call.value tid) = none := by
  cases call with
  | setTid => exact restartCode?_tid bounded
  | setFS => exact (by decide : Errno.restartCode? 0 = none)
  | refusedFS => exact (by decide : Errno.restartCode? Errno.EPERM.result = none)

theorem step {s tid t e} (site : Pending s tid t e) (call : StartupCall e) (bounded : tid.val ≤ pidMaxLimit)
    (ans : List Answer) :
    Engine.step P s (.reply ans) = if ans = [] then .next (call.after s tid t) [] else .reject :=
  call.step_of_normal site (call.normal_of_bounded bounded) ans

/-- Construct the solo successor of the selected child reply, with matching return registers,
output bytes and the exact decision recorded by the frozen observer. -/
theorem accepted {j s tid jt st e left right ans finish events}
    (joint : Pending j tid jt e) (solo : Pending s tid st e) (call : StartupCall e)
    (normal : Errno.restartCode? (call.value tid) = none)
    (queue : Llama2c.pipeBytes j left = Llama2c.pipeBytes s right)
    (observed : Engine.step P j (.reply ans) = .next finish events) :
    ans = [] ∧ events = [] ∧ finish = call.after j tid jt ∧
      Engine.step P s (.reply ans) = .next (call.after s tid st) events ∧
      SameChildStep tid left right ⟨j,.reply ans,finish,events⟩ ⟨s,.reply ans,call.after s tid st,events⟩ := by
  rw [call.step_of_normal joint normal ans] at observed
  split at observed
  next empty =>
    obtain ⟨rfl, rfl⟩ := Step.Result.next.inj observed
    refine ⟨empty,rfl,rfl,by rw [call.step_of_normal solo normal ans, ite_eq_left empty],
      ⟨rfl, ?_, rfl, queue, ?_, ?_⟩⟩
    · change (_ == some tid || _) = true
      simp [solo.current]
    · cases call <;> exact queue
    · have jp : (j.external.task? tid).map Task.phase = some (.syscall e) := by simp [joint.found, joint.phase]
      have sp : (s.external.task? tid).map Task.phase = some (.syscall e) := by simp [solo.found, solo.phase]
      change (match (j.external.task? tid).map Task.phase, (s.external.task? tid).map Task.phase with
        | some (.syscall x), some (.syscall y) | some (.blocked x _), some (.blocked y _) => x = y
        | some (.exiting x), some (.exiting y) => x = y
        | some (.trapped x), some (.trapped y) => x = y
        | _, _ => _)
      rw [jp, sp]
  next => contradiction

theorem pair {j s tid jt st e left right ans finish events}
    (joint : Pending j tid jt e) (solo : Pending s tid st e) (call : StartupCall e)
    (bounded : tid.val ≤ pidMaxLimit)
    (queue : Llama2c.pipeBytes j left = Llama2c.pipeBytes s right)
    (observed : Engine.step P j (.reply ans) = .next finish events) :
    ∃ u, Engine.step P s (.reply ans) = .next u events ∧
      SameChildStep tid left right ⟨j, .reply ans, finish, events⟩ ⟨s, .reply ans, u, events⟩ ∧
      Machine.ThreadContext.capture finish = Machine.ThreadContext.capture u := by
  obtain ⟨_,_,rfl,step,same⟩ := call.accepted joint solo (call.normal_of_bounded bounded) queue observed
  exact ⟨_,step,same,rfl⟩

end StartupCall
end ProvableZdr.Gate.FrameProofs
