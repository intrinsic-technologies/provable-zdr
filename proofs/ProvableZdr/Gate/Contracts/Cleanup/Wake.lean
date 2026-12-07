import ProvableZdr.Gate.Contracts.Cleanup.SignalState
import LinuxUserProofs.VM.GrowingStacks
import LinuxUserProofs.VM.KvmRelease
import LinuxUserProofs.Step.Tasks
import ProvableZdr.Gate.LinuxLemmas.Close

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- Timer expiry restores the original CPU selection. The sleeping task is
parked at its saved return point with zero in RAX. -/
private def wakeKernel (k : KernelData) (task : Task) (entry : SyscallEntry) (time : TimeState) :=
  let running := ({k with current := some pid1} : KernelData).setTask pid1 {task with phase := .syscall entry}
  let sampled := {running with time}
  let parked := sampled.setTask pid1 {task with phase := .parked (entry.complete 0)}
  {parked with current := k.current}

private theorem timer_body {ctx : Syscalls.Context} {task : Task} {entry : SyscallEntry}
    {sleep : Sleep} {sec ns : Nat} {time : TimeState} {rest : List Answer}
    (found : ctx.kernel.task? pid1 = some task) (blocked : task.phase = .blocked entry (.sleep sleep))
    (off : ctx.kernel.current ≠ some pid1) (packet : ctx.answers = .value sec :: .value ns :: rest)
    (fits : sec < 2^64) (sample : ctx.kernel.time.observe sleep.deadline.clock
      ⟨BitVec.ofNat 64 sec, ns⟩ = some time)
    (due : sleep.deadline.nanoseconds ≤ (TimeSpec.mk (BitVec.ofNat 64 sec) ns).toNanoseconds) :
    resumeStep pid1 ctx = .ok (0,{ctx with kernel := wakeKernel ctx.kernel task entry time, answers := rest}) := by
  have normal : (some (Answer.value sec) != some Answer.interrupt) = true := rfl
  have noRestart : ((0 : BitVec 64) == Errno.ERESTART_RESTARTBLOCK.result) = false := rfl
  have zeroCode : Errno.restartCode? 0 = none := rfl
  have cpu : (ctx.kernel.current == some pid1) = false := beq_eq_false_iff_ne.mpr off
  change ctx.kernel.tasks[pid1]? = some task at found
  simp only [KernelData.task?, KernelData.setTask, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, resumeStep, found, blocked, cpu, packet, waitOperations, Time.Nanosleep.resume,
    Time.readExpiry, Time.readAtOrAfter, Time.readTime, readAnswer, setTime, getCurrent, getCurrentTask,
    modifyCurrentTask, KernelData.currentTask?, Wait.releaseOrder,
    Wait.references, setReleased_eq, KernelData.releaseOutputs_self, KernelData.releaseOutputs_of_sockets,
    readIfNext, peekAnswer?, Bool.not_false, ite_true, if_true,
    modifyKernel, setKernel,
    liftM, monadLift, MonadLift.monadLift, StateT.lift, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, get, getThe,
    MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, StateT.map, discard, Functor.mapConst,
    Function.const_apply, Function.comp_apply, Option.bind_some, List.head?_cons,
    Bool.and_false, noRestart, Bool.false_eq_true, ↓reduceIte, Bool.false_and, List.filter_nil,
    List.foldlM_nil, sample, Nat.not_le.mpr fits, Int.not_lt.mpr due,
    normal, zeroCode, Std.compare_self, List.append_nil, wakeKernel]

private theorem wake_quiet {k : KernelData} {t e time} (quiet : Pid1SignalsQuiet k)
    (found : k.task? pid1 = some t) : Pid1SignalsQuiet (wakeKernel k t e time) := by
  let selected : KernelData := {k with current := some pid1}
  let running := selected.setTask pid1 {t with phase := .syscall e}
  let sampled := {running with time}
  have q : Pid1SignalsQuiet selected := quiet.of_tables rfl rfl
  have run : Pid1SignalsQuiet running := q.setPhase found _
  have sampledQ : Pid1SignalsQuiet sampled := run.of_tables rfl rfl
  have lookup : sampled.task? pid1 = some {t with phase := .syscall e} := by
    change running.task? pid1 = _
    simp [running, task?_setTask]
  exact (sampledQ.setPhase lookup (.parked (e.complete 0))).of_tables rfl rfl

/-- A valid expiry packet for either timer mode runs the actual resume syscall,
including first-pass stack handling and driver release on completion. -/
private theorem timer_run_packet {k : KernelData} {task : Task} {entry : SyscallEntry} {sleep : Sleep}
    {sec ns : Nat} {time : TimeState} (rest : List Answer) (cpu : CpuInfo) (kvm : VM.NoKvm k)
    (found : k.task? pid1 = some task) (blocked : task.phase = .blocked entry (.sleep sleep))
    (off : k.current ≠ some pid1) (fits : sec < 2^64)
    (sample : k.time.observe sleep.deadline.clock ⟨BitVec.ofNat 64 sec, ns⟩ = some time)
    (due : sleep.deadline.nanoseconds ≤ (TimeSpec.mk (BitVec.ofNat 64 sec) ns).toNanoseconds) :
    Syscalls.run k (.value sec :: .value ns :: rest) (Syscalls.resume pid1) cpu =
      (if rest.isEmpty then .ok ⟨.returns 0, wakeKernel k task entry time, []⟩ else .error (.input .extra)) := by
  let initial : Syscalls.Context := ⟨k, .value sec :: .value ns :: rest, [], none, cpu⟩
  let final : Syscalls.Context := ⟨wakeKernel k task entry time, rest, [], some [], cpu⟩
  let body := withDriverReleaseOnCompletion pid1 (resumeStep pid1)
  have raw : resumeStep pid1 {initial with failedGrowths := some []} = .ok (0, final) :=
    timer_body found blocked off rfl fits sample due
  have noKvm : VM.NoKvm final.kernel := ⟨kvm.files, kvm.vms⟩
  have released := VM.releaseUnheld_run_of_allKvmReferenced task.space final noKvm.allKvmReferenced
  have finalTask : final.kernel.task? pid1 = some {task with phase := .parked (entry.complete 0)} := by
    change (KernelData.setTask _ pid1 _).task? pid1 = _
    simp [task?_setTask]
  have wrapped : body.run {initial with failedGrowths := some []} = .ok (0,final) := by
    simp [body, withDriverReleaseOnCompletion, StateT.run, get, getThe, MonadStateOf.get, StateT.get,
      bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, initial, found, raw,
      finalTask, Driver.releaseUnheld, released]
  have grown := VM.growingStacks_run_ok body initial final 0 wrapped
  change Syscalls.run k _ (growingStacks body) cpu = _
  simp only [Syscalls.run, runOutcome, StateT.run_map, initial] at grown ⊢
  rw [grown]
  cases rest <;> rfl

/-- A due expiry consumes exactly its two clock words. Any trailing answer
rejects the packet even when the task and timer are ready. -/
theorem pid1_sleep_expiry_reject_extra {s : KernelState} {task : Task} {entry : SyscallEntry}
    {sleep : Sleep} {sec ns : Nat} {time : TimeState} (extra : Answer) (rest : List Answer)
    (kvm : VM.NoKvm s.external) (found : s.external.task? pid1 = some task)
    (blocked : task.phase = .blocked entry (.sleep sleep)) (off : s.external.current ≠ some pid1)
    (fits : sec < 2^64) (sample : s.external.time.observe sleep.deadline.clock
      ⟨BitVec.ofNat 64 sec,ns⟩ = some time)
    (due : sleep.deadline.nanoseconds ≤ (TimeSpec.mk (BitVec.ofNat 64 sec) ns).toNanoseconds) :
    Engine.step Spec.P s (.resume pid1 (.value sec :: .value ns :: extra :: rest)) = .reject := by
  have failed := timer_run_packet (extra :: rest) (Engine.cpuInfo Spec.P) kvm found blocked off fits sample due
  simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false] at failed
  simp only [Engine.step,failed,Step.Result.ofStop]
  repeat' first | split | rfl

private theorem expiry_transition {s u : KernelState} {p events} {task : Task}
    {entry : SyscallEntry} {sleep : Sleep} {sec ns : Nat} {time : TimeState}
    (kvm : VM.NoKvm s.external)
    (found : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry (.sleep sleep))
    (off : s.external.current ≠ some pid1) (fits : sec < 2^64)
    (sample : s.external.time.observe sleep.deadline.clock ⟨BitVec.ofNat 64 sec, ns⟩ = some time)
    (due : sleep.deadline.nanoseconds ≤ (TimeSpec.mk (BitVec.ofNat 64 sec) ns).toNanoseconds)
    (step : Engine.step p s (.resume pid1 [.value sec, .value ns]) = .next u events) :
    u.external = wakeKernel s.external task entry time ∧ events = [] := by
  have ran := timer_run_packet [] (Engine.cpuInfo p) kvm found blocked off fits sample due
  simp only [List.isEmpty_nil,ite_true] at ran
  let held := match s.external.currentTask? with
    | some t => match t.phase with
      | .syscall _ | .trapped _ => true
      | .user => (Machine.ThreadContext.capture s).inShadow
      | .parked _ | .starting _ _ | .blocked _ _ | .interrupted _ _ | .exiting _ | .exec => false
    | none => false
  generalize notifying : (s.external.current.isNone && s.external.notifyingChild.isSome) = notify
  generalize exiting : (s.external.task? pid1).any
    (fun t => t.exitWork.isSome || (s.external.process? t.process).any (·.groupExit.isSome)) = killing
  simp only [Engine.step, notifying, exiting, ran] at step
  change (if notify then .reject else if killing then .reject else if held then .reject else
    Rseq.guardTransition s.external (wakeKernel s.external task entry time)
      (fun _ => .next {s with external := wakeKernel s.external task entry time} [])) = Step.Result.next u events at step
  cases notify <;> cases killing <;> cases h : held <;>
    simp [h, Rseq.guardTransition] at step
  split at step
  · obtain ⟨rfl,rfl⟩ := step
    exact ⟨rfl,rfl⟩
  · contradiction

/-- Expiry of either a relative or absolute PID 1 sleep parks the original task
with a successful return and emits no events. -/
theorem pid1_sleep_expiry_parked {s u : KernelState} {p events} {task : Task}
    {entry : SyscallEntry} {sleep : Sleep} {sec ns : Nat} {time : TimeState}
    (kvm : VM.NoKvm s.external)
    (found : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry (.sleep sleep))
    (off : s.external.current ≠ some pid1) (fits : sec < 2^64)
    (sample : s.external.time.observe sleep.deadline.clock ⟨BitVec.ofNat 64 sec, ns⟩ = some time)
    (due : sleep.deadline.nanoseconds ≤ (TimeSpec.mk (BitVec.ofNat 64 sec) ns).toNanoseconds)
    (step : Engine.step p s (.resume pid1 [.value sec, .value ns]) = .next u events) :
    u.external.task? pid1 = some {task with phase := .parked (entry.complete 0)} ∧ events = [] := by
  obtain ⟨kernel, empty⟩ := expiry_transition kvm found blocked off fits sample due step
  refine ⟨?_, empty⟩
  rw [kernel]
  change (KernelData.setTask _ pid1 _).task? pid1 = _
  simp [task?_setTask]

/-- A successful timer wake preserves the NSM request log. -/
theorem pid1_sleep_expiry_nsmRequests {s u : KernelState} {p events} {task : Task}
    {entry : SyscallEntry} {sleep : Sleep} {sec ns : Nat} {time : TimeState}
    (kvm : VM.NoKvm s.external)
    (found : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry (.sleep sleep))
    (off : s.external.current ≠ some pid1) (fits : sec < 2^64)
    (sample : s.external.time.observe sleep.deadline.clock ⟨BitVec.ofNat 64 sec, ns⟩ = some time)
    (due : sleep.deadline.nanoseconds ≤ (TimeSpec.mk (BitVec.ofNat 64 sec) ns).toNanoseconds)
    (step : Engine.step p s (.resume pid1 [.value sec, .value ns]) = .next u events) :
    u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
  rw [(expiry_transition kvm found blocked off fits sample due step).1]
  rfl

/-- The same transition preserves the private and shared signal queues. -/
theorem Pid1SignalsQuiet.resume_sleep {s u : KernelState} {p events} {task : Task}
    {entry : SyscallEntry} {sleep : Sleep} {sec ns : Nat} {time : TimeState}
    (quiet : Pid1SignalsQuiet s.external) (kvm : VM.NoKvm s.external)
    (found : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry (.sleep sleep))
    (off : s.external.current ≠ some pid1) (fits : sec < 2^64)
    (sample : s.external.time.observe sleep.deadline.clock ⟨BitVec.ofNat 64 sec, ns⟩ = some time)
    (due : sleep.deadline.nanoseconds ≤ (TimeSpec.mk (BitVec.ofNat 64 sec) ns).toNanoseconds)
    (step : Engine.step p s (.resume pid1 [.value sec, .value ns]) = .next u events) :
    Pid1SignalsQuiet u.external := by
  obtain ⟨kernel, _⟩ := expiry_transition kvm found blocked off fits sample due step
  rw [kernel]
  exact wake_quiet quiet found

end ProvableZdr.Gate.Proof.Cleanup
