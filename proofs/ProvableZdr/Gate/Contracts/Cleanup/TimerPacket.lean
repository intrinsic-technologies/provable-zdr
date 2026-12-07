import ProvableZdr.Gate.Contracts.Cleanup.Wake
import ProvableZdr.Gate.Contracts.Cleanup.Signals

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs

private inductive TimerInput
  | missing
  | invalid
  | fired (sec ns : Nat) (time : TimeState) (rest : List Answer)

private def timerInput (clock : TimeState) (sleep : Sleep) : List Answer → TimerInput
  | [] | [.value _] => .missing
  | .value sec :: .value ns :: rest =>
    if sec ≥ 2^64 then .invalid else
    let now : TimeSpec := ⟨BitVec.ofNat 64 sec,ns⟩
    match clock.observe sleep.deadline.clock now with
    | none => .invalid
    | some time => if now.toNanoseconds < sleep.deadline.nanoseconds then .invalid else .fired sec ns time rest
  | _ => .invalid

private theorem read_timer (ctx : Syscalls.Context) (sleep : Sleep) :
    Time.Nanosleep.resume sleep ctx = match timerInput ctx.kernel.time sleep ctx.answers with
    | .missing => .error (.input .missing)
    | .invalid => .error (.input .invalid)
    | .fired _ _ time rest => .ok (.returns 0,{ctx with answers := rest,kernel := {ctx.kernel with time}}) := by
  rcases ctx with ⟨k,answers,events,growth,cpu⟩
  cases answers with
  | nil => rfl
  | cons a tail =>
    cases a <;> try rfl
    case value sec =>
      cases tail with
      | nil => rfl
      | cons a rest =>
        cases a <;> try rfl
        case value ns =>
          by_cases tooLarge : sec ≥ 2^64
          all_goals try cases sample : k.time.observe sleep.deadline.clock ⟨BitVec.ofNat 64 sec,ns⟩
          all_goals by_cases early : (TimeSpec.mk (BitVec.ofNat 64 sec) ns).toNanoseconds < sleep.deadline.nanoseconds
          all_goals simp [Time.Nanosleep.resume,Time.readExpiry,Time.readAtOrAfter,Time.readTime,readAnswer,setTime,
            timerInput,get,getThe,MonadStateOf.get,StateT.get,set,MonadStateOf.set,StateT.set,bind,StateT.bind,
            pure,StateT.pure,Except.pure,Except.bind,discard,Functor.mapConst,Function.comp_apply,
            StateT.map,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,modifyKernel,setKernel,
            tooLarge,sample,early,throw,throwThe,MonadExceptOf.throw,StateT.lift]

private def running (ctx : Syscalls.Context) (t : Task) (e : SyscallEntry) : Syscalls.Context :=
  {ctx with kernel := ({ctx.kernel with current := some pid1} : KernelData).setTask pid1 {t with phase := .syscall e}}

private theorem invalid_body {ctx : Syscalls.Context} {task : Task} {entry : SyscallEntry} {sleep : Sleep}
    {err : ReplyError} (found : ctx.kernel.task? pid1 = some task) (blocked : task.phase = .blocked entry (.sleep sleep))
    (off : ctx.kernel.current ≠ some pid1) (normal : ctx.answers.head? ≠ some .interrupt)
    (bad : Time.Nanosleep.resume sleep (running ctx task entry) = .error (.input err)) :
    resumeStep pid1 ctx = .error (.input err) := by
  have noSignal : (ctx.answers.head? != some Answer.interrupt) = true := bne_iff_ne.mpr normal
  have cpu : (ctx.kernel.current == some pid1) = false := beq_eq_false_iff_ne.mpr off
  change ctx.kernel.tasks[pid1]? = some task at found
  simp only [resumeStep,KernelData.task?,Std.TreeMap.get?_eq_getElem?,found,blocked,waitOperations,
    cpu,noSignal,↓reduceIte,get,getThe,MonadStateOf.get,StateT.get,setKernel,
    readIfNext,peekAnswer?,Bool.not_false,ite_true,
    modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,
    bind,StateT.bind,Except.bind,pure,StateT.pure,Except.pure,Bool.false_and,Bool.false_eq_true]
  unfold running at bad
  rw [bad]

private theorem invalid_engine {s : KernelState} {answers : List Answer} {task : Task}
    {entry : SyscallEntry} {sleep : Sleep} {err : ReplyError}
    (found : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry (.sleep sleep))
    (off : s.external.current ≠ some pid1) (normal : answers.head? ≠ some .interrupt)
    (kind : err = .missing ∨ err = .invalid)
    (bad : ∀ ctx : Syscalls.Context, ctx.kernel = s.external → ctx.answers = answers →
      Time.Nanosleep.resume sleep (running ctx task entry) = .error (.input err)) :
    Engine.step Spec.P s (.resume pid1 answers) = .reject := by
  let seed : Syscalls.Context := ⟨s.external,answers,[],none,Engine.cpuInfo Spec.P⟩
  let trial := {seed with failedGrowths := some []}
  let body := withDriverReleaseOnCompletion pid1 (resumeStep pid1)
  have raw : resumeStep pid1 trial = .error (.input err) :=
    invalid_body found blocked off normal (bad trial rfl rfl)
  have lookup : trial.kernel.task? pid1 = some task := found
  have wrapped : body.run trial = .error (.input err) := by
    simp [body,withDriverReleaseOnCompletion,StateT.run,get,getThe,MonadStateOf.get,StateT.get,
      bind,StateT.bind,Except.bind,pure,Except.pure,lookup,raw]
  have stopped := VM.growingStacks_run_error body seed (.input err) wrapped (by
    rcases kind with rfl | rfl <;> intro _ _ _ _ eqn <;> cases eqn)
  have failed : Syscalls.run s.external answers (Syscalls.resume pid1) (Engine.cpuInfo Spec.P) = .error (.input err) := by
    change Syscalls.run _ _ (growingStacks body) _ = _
    simp only [Syscalls.run,runOutcome,StateT.run_map]
    unfold seed at stopped
    rw [stopped]; rfl
  simp only [Engine.step,failed,Step.Result.ofStop]
  repeat' first | split | rfl

private theorem fired_packet {k : KernelData} {sleep : Sleep} {answers sec ns time rest}
    (ok : timerInput k.time sleep answers = .fired sec ns time rest) :
    answers = .value sec :: .value ns :: rest ∧ sec < 2^64 ∧
      k.time.observe sleep.deadline.clock ⟨BitVec.ofNat 64 sec,ns⟩ = some time ∧
      sleep.deadline.nanoseconds ≤ (TimeSpec.mk (BitVec.ofNat 64 sec) ns).toNanoseconds := by
  cases answers with
  | nil => contradiction
  | cons first tail =>
    cases first <;> try contradiction
    case value a =>
      cases tail with
      | nil => contradiction
      | cons second tail =>
        cases second <;> try contradiction
        case value b =>
          simp only [timerInput] at ok
          split at ok <;> try contradiction
          rename_i good
          split at ok <;> try contradiction
          rename_i t observed
          split at ok <;> try contradiction
          rename_i due
          cases ok
          exact ⟨rfl,by omega,observed,by omega⟩

/-- Inverting any accepted resume of PID 1's quiet sleep recovers exactly two
clock words and the observed, due deadline. This applies to both sleep modes. -/
theorem pid1_sleep_resume_packet {s u : KernelState} {answers events} {task : Task}
    {entry : SyscallEntry} {sleep : Sleep} (kvm : VM.NoKvm s.external)
    (found : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry (.sleep sleep))
    (off : s.external.current ≠ some pid1) (quiet : task.signalPending = false)
    (accepted : Engine.step Spec.P s (.resume pid1 answers) = .next u events) :
    ∃ sec ns time, answers = [.value sec,.value ns] ∧ sec < 2^64 ∧
      s.external.time.observe sleep.deadline.clock ⟨BitVec.ofNat 64 sec,ns⟩ = some time ∧
      sleep.deadline.nanoseconds ≤ (TimeSpec.mk (BitVec.ofNat 64 sec) ns).toNanoseconds := by
  have normal : answers.head? ≠ some .interrupt := by
    intro interrupt
    obtain ⟨rest,rfl⟩ := List.head?_eq_some_iff.mp interrupt
    rw [pid1_nanosleep_reject_interrupt rest found blocked off quiet] at accepted
    contradiction
  have impossible {err : ReplyError} (kind : err = .missing ∨ err = .invalid)
      (bad : ∀ ctx : Syscalls.Context, ctx.kernel = s.external → ctx.answers = answers →
        Time.Nanosleep.resume sleep (running ctx task entry) = .error (.input err)) : False := by
    rw [invalid_engine found blocked off normal kind bad] at accepted
    contradiction
  cases parsed : timerInput s.external.time sleep answers with
  | missing =>
    exfalso
    apply impossible (Or.inl (rfl : ReplyError.missing = .missing))
    intro ctx kernel packet
    rw [read_timer]
    have key : timerInput (running ctx task entry).kernel.time sleep (running ctx task entry).answers =
        timerInput s.external.time sleep answers := by
      change timerInput ctx.kernel.time sleep ctx.answers = _; rw [kernel,packet]
    rw [key,parsed]
  | invalid =>
    exfalso
    apply impossible (Or.inr (rfl : ReplyError.invalid = .invalid))
    intro ctx kernel packet
    rw [read_timer]
    have key : timerInput (running ctx task entry).kernel.time sleep (running ctx task entry).answers =
        timerInput s.external.time sleep answers := by
      change timerInput ctx.kernel.time sleep ctx.answers = _; rw [kernel,packet]
    rw [key,parsed]
  | fired sec ns time rest =>
    obtain ⟨rfl,fits,sample,due⟩ := fired_packet (k := s.external) parsed
    cases rest with
    | nil => exact ⟨sec,ns,time,rfl,fits,sample,due⟩
    | cons extra rest =>
      rw [pid1_sleep_expiry_reject_extra extra rest kvm found blocked off fits sample due] at accepted
      contradiction

end ProvableZdr.Gate.Proof.Cleanup
