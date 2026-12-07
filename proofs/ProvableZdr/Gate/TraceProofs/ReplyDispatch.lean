import ProvableZdr.Gate.TraceProofs.StartupReply
import ProvableZdr.Gate.TraceProofs.RunDispatch
import LinuxUserProofs.Process.StreamQuery

/-! Kernel replies in the joint and solo runs, using the VM port at the gate's pin. -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUser.Machine LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.EngineProjection

/-- The initial kernel facts needed to dispatch an unfiltered pending call. -/
structure PendingEntry (s : KernelState) (tid : Tid) (t : Task) (e : SyscallEntry) : Prop where
  current : s.external.current = some tid
  found : s.external.task? tid = some t
  phase : t.phase = .syscall e
  filters : t.seccompFilters = []

private theorem queryEntry {s tid t e} (site : StartupCall.Pending s tid t e) :
    PendingEntry s tid t e := ⟨site.current, site.found, site.phase, site.filters⟩

/-- What a returning handler leaves for the engine's common completion path. The entry
may change during the call, for example when the handler installs a new FS base. -/
structure ReturningReply (s : KernelState) (tid : Tid) (e : SyscallEntry) (answers : List Answer)
    (k : KernelData) (t : Task) (saved : SyscallEntry) (value : BitVec 64) (events : List Event) : Prop where
  executed : Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff)
    (Engine.syscallArguments e.context) answers profileCpu = .ok ⟨.returns value, k, events⟩
  current : k.current = some tid
  found : k.task? tid = some t
  pending : t.phase = .syscall saved
  quiet : t.signalPending = false
  refresh : t.rseqNotify = false
  areas : Rseq.areasKept s.external k = true

def replyAfter (s : KernelState) (tid : Tid) (k : KernelData) (t : Task)
    (saved : SyscallEntry) (value : BitVec 64) : KernelState :=
  returned s saved value (k.setTask tid {t with phase := .user})

/-- An admitted returning syscall has already passed the model's restart-code check. -/
theorem accepted_return_normal {j tid jt e k answers value ev finish events}
    (site : PendingEntry j tid jt e)
    (run : Syscalls.execute j.external (e.context.get .rax &&& 0xffffffff) (Engine.syscallArguments e.context)
      answers (Engine.cpuInfo P) = .ok ⟨.returns value,k,ev⟩)
    (actual : Engine.step P j (.reply answers) = .next finish events) : Errno.restartCode? value = none := by
  obtain ⟨ref,pending,task,entry⟩ := pendingSyscall?_of site.current site.found site.phase
  simp only [Engine.step,site.current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,pending,
    Engine.replySyscall,Engine.seccompVerdict,task,site.filters,entry,syscallNumber_eq,run,
    Engine.completeSyscall,Rseq.guardTransition] at actual
  cases code : Errno.restartCode? value with
  | none => rfl
  | some code =>
    simp only [code,Option.isSome_some,↓reduceIte] at actual
    have stop : ∀ {c : Prop} [Decidable c] {a b : Gap},
        (if c then Step.Result.gap a else Step.Result.gap b) ≠ Step.Result.next finish events := by
      intro c _ a b h
      by_cases hc : c <;> simp [hc] at h
    repeat' split at actual
    all_goals first | contradiction | exact (stop actual).elim

/-- Pair a returning child decision after evaluating its handler on both kernels.
The observer compares the two initial saved entries. Its next user step sees the
matching registers installed from the possibly updated saved entry. -/
theorem pair_returning_reply {j s tid jt st e answers jk sk jt' st' saved value events left right}
    (joint : PendingEntry j tid jt e) (solo : PendingEntry s tid st e)
    (jl : ReturningReply j tid e answers jk jt' saved value events)
    (sl : ReturningReply s tid e answers sk st' saved value events)
    (normal : Errno.restartCode? value = none)
    (before : Llama2c.pipeBytes j left = Llama2c.pipeBytes s right)
    (after : Llama2c.pipeBytes {j with external := jk} left =
      Llama2c.pipeBytes {s with external := sk} right) :
    let je : Edge := ⟨j, .reply answers, replyAfter j tid jk jt' saved value, events⟩
    let se : Edge := ⟨s, .reply answers, replyAfter s tid sk st' saved value, events⟩
    Engine.step P j je.decision = .next je.after events ∧
      Engine.step P s se.decision = .next se.after events ∧
      SameChildStep tid left right je se ∧ ThreadContext.capture je.after = ThreadContext.capture se.after := by
  intro je se
  refine ⟨engine_reply_returns _ _ _ _ _ _ _ _ _ joint.current joint.found joint.phase joint.filters
    jl.executed rfl normal jl.current jl.found jl.pending jl.quiet jl.refresh jl.areas,
    engine_reply_returns _ _ _ _ _ _ _ _ _ solo.current solo.found solo.phase solo.filters
    sl.executed rfl normal sl.current sl.found sl.pending sl.quiet sl.refresh sl.areas, ?_, rfl⟩
  refine ⟨rfl, ?_, rfl, before, after, ?_⟩
  · change (s.external.current == some tid || _) = true
    simp [solo.current]
  · change (match (j.external.task? tid).map Task.phase, (s.external.task? tid).map Task.phase with
      | some (.syscall x), some (.syscall y) | some (.blocked x _), some (.blocked y _) => x = y
      | some (.exiting x), some (.exiting y) => x = y
      | some (.trapped x), some (.trapped y) => x = y
      | _, _ => _)
    simp only [joint.found, solo.found, Option.map_some, joint.phase, solo.phase]

/-- The query resolves its fd number to a pipe opened without O_PATH. The fd number
comes from the common entry. Tables, open descriptions and pipe IDs may differ. -/
structure PipeQuerySite (k : KernelData) (raw : RawArguments) where
  table : FileTable
  files : k.currentFileTable? = some table
  descr : DescriptorContext k table
  fd : (raw.arg1.setWidth 32).toNat = descr.descriptor
  id : PipeId
  pipe : descr.openFile.target = .pipe id
  opened : descr.openFile.hasFlag OpenFlags.O_PATH = false

theorem pipe_query_execute {k raw} (q : StreamQuery raw) (site : PipeQuerySite k raw)
    (referenced : k.allKvmReferenced = true) (present : k.currentTask?.isSome = true)
    (answers : List Answer) (cpu : CpuInfo) :
    Syscalls.execute k q.number raw answers cpu =
      if answers = [] then .ok ⟨.returns q.result, k, []⟩ else .error (.input .extra) := by
  let ctx : Context := ⟨k, answers, [], none, cpu⟩
  have ran (growth : Option (List (AddressSpaceId × Nat))) :=
    q.run {ctx with failedGrowths := growth} site.files site.descr site.fd site.pipe site.opened
  cases q with
  | seek whence =>
    exact runOutcome_release_rest k k answers answers _ _ (ran none) referenced present
  | winsize request =>
    exact runOutcome_release_rest k k answers answers _ _
      (growingStacks_run_ok _ ctx _ _ (ran (some []))) referenced present

/-- An admitted reply to a stream query determines the exact empty answer list.
Its errno is installed on both CPUs and both kernels retain all their pipe data. -/
theorem pair_pipe_query {j s tid jt st e answers left right finish events}
    (joint : StartupCall.Pending j tid jt e) (solo : StartupCall.Pending s tid st e)
    (q : StreamQuery (Engine.syscallArguments e.context))
    (number : e.context.get .rax &&& 0xffffffff = q.number)
    (jl : PipeQuerySite j.external (Engine.syscallArguments e.context))
    (sl : PipeQuerySite s.external (Engine.syscallArguments e.context))
    (before : Llama2c.pipeBytes j left = Llama2c.pipeBytes s right)
    (observed : Engine.step P j (.reply answers) = .next finish events) :
    answers = [] ∧ events = [] ∧ finish = replyAfter j tid j.external jt e q.result ∧
      let next := replyAfter s tid s.external st e q.result
      Engine.step P s (.reply answers) = .next next events ∧
        SameChildStep tid left right ⟨j,.reply answers,finish,events⟩ ⟨s,.reply answers,next,events⟩ ∧
        ThreadContext.capture finish = ThreadContext.capture next := by
  have compute {m t} (site : StartupCall.Pending m tid t e) (file : PipeQuerySite m.external _) :=
    pipe_query_execute q file site.kvm.allKvmReferenced
      (by simp [KernelData.currentTask?, site.current, site.found]) answers profileCpu
  have jc := compute joint jl
  by_cases empty : answers = []
  · have returnedOn {m t} (site : StartupCall.Pending m tid t e) (file : PipeQuerySite m.external _) :
        ReturningReply m tid e answers m.external t e q.result [] :=
      ⟨by rw [number, compute site file, ite_eq_left empty], site.current, site.found, site.phase,
        site.quiet, site.refresh, areasKept_of_memory rfl rfl⟩
    have normal : Errno.restartCode? q.result = none := by
      cases q with
      | seek => exact (by decide : Errno.restartCode? Errno.ESPIPE.result = none)
      | winsize => exact (by decide : Errno.restartCode? Errno.ENOTTY.result = none)
    obtain ⟨hj, hs, paired, regs⟩ := pair_returning_reply (queryEntry joint) (queryEntry solo) (returnedOn joint jl)
      (returnedOn solo sl) normal before before
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (hj.symm.trans observed)
    exact ⟨empty,rfl,rfl,hs,paired,regs⟩
  · obtain ⟨ref, pending, task, entry⟩ := pendingSyscall?_of joint.current joint.found joint.phase
    simp only [Engine.step, joint.current, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
      ite_false, pending, Engine.replySyscall, Engine.seccompVerdict, task, joint.filters, entry,
      syscallNumber_eq, number, jc, ite_eq_right empty] at observed
    contradiction

end ProvableZdr.Gate.FrameProofs
