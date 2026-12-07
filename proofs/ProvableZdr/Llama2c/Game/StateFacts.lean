import LinuxUser.Engine
import LinuxUserPrelude.Entry.Descriptors
import X86Proofs.Step.ReadyToStepCore
import LinuxUserProofs.Step.StringModel
import LinuxUserProofs.VM.Agrees
import LinuxUserProofs.VM.Engine
import LinuxUserProofs.VM.PendingCall
import LinuxUserProofs.Lift.Engine
import ProvableZdr.Spec.Llama2c.EngineRules
import ProvableZdr.Spec.Llama2c.TtyLaunch

/-! Per-state facts about the launched task, exported for the gate.

* `UserReady`: when the task is current and running user code, the machine is ready to step
  (`X86Proofs.ReadyToStepCore`).
* `PendingReadOpen`: when the task is current with a pending `read` (0) or `readv` (19), the
  descriptor in its first argument (low 32 bits, as the kernel reads it) is open.
* `PendingCallAllowed`: a call the task has issued and the kernel has not answered yet meets the
  rules of a completed one (`Spec.Llama2c.CallOk`): its number and registers meet `argsOk`, and an
  `open` names `/m` or `/t`.

Every live state of the game has `StateFacts` (`Strategy.facts`, `Segment.facts`,
`ExpiryInvariant.facts`), so they hold at the end of every decision prefix that has not stopped
(`EntryGame.prefixStateFacts`).

The constructors below cover the usual live states: a lifted thread running user code
(`of_running`, `of_threadRel`, `of_engineReady`), a pending syscall (`of_pendingCall`,
`of_pendingCall_other`, `of_syscall`), and a task that is not current or not in the user phase. -/

namespace ProvableZdr.Llama2c.Composition

open LinuxUser LinuxUserPrelude

/-- The launched task, current in user mode, is ready to step. -/
def UserReady (s : KernelState) (tid : Tid) : Prop :=
  s.external.current = some tid → (s.external.task? tid).map Task.phase = some .user →
    X86Proofs.ReadyToStepCore s

/-- A pending `read` or `readv` of the launched task names an open descriptor. -/
def PendingReadOpen (s : KernelState) (tid : Tid) : Prop :=
  ∀ caller, s.external.pendingSyscall? tid = some caller →
    ((Engine.syscallNumber caller.entry.context).toNat = 0 ∨
      (Engine.syscallNumber caller.entry.context).toNat = 19) →
    ∃ f, descriptorFile? s tid ((Engine.syscallArguments caller.entry.context).arg1.setWidth 32).toNat = some f

/-- A call with number `number` and registers `args`, made in state `s`, meets the completed-call
    rules: `argsOk`, and an `open` names `/m` or `/t` (`Spec.Llama2c.CallOk` without the task). -/
def CallArgsOk (s : KernelState) (number : Nat) (args : Syscalls.RawArguments) : Prop :=
  ProvableZdr.Spec.Llama2c.argsOk number args = true ∧
    (number = ProvableZdr.Spec.Llama2c.SYS_open → ProvableZdr.Spec.Llama2c.OpenPathOk s args.arg1)

/-- A call the launched task has issued and the kernel has not answered yet meets the
    completed-call rules. -/
def PendingCallAllowed (s : KernelState) (tid : Tid) : Prop :=
  ∀ ref : KernelData.PendingSyscall s.external tid,
    CallArgsOk s (Engine.syscallNumber ref.entry.context).toNat (Engine.syscallArguments ref.entry.context)

/-- Nothing is pending: the read fact holds vacuously. -/
theorem PendingReadOpen.of_none {s : KernelState} {tid : Tid}
    (h : s.external.pendingSyscall? tid = none) : PendingReadOpen s tid := by
  intro caller pending; rw [h] at pending; cases pending

/-- The pending call is neither `read` nor `readv`: the read fact holds vacuously. -/
theorem PendingReadOpen.of_number {s : KernelState} {tid : Tid}
    (h : ∀ caller, s.external.pendingSyscall? tid = some caller →
      (Engine.syscallNumber caller.entry.context).toNat ≠ 0 ∧
        (Engine.syscallNumber caller.entry.context).toNat ≠ 19) :
    PendingReadOpen s tid := by
  intro caller pending nr
  obtain ⟨h0, h19⟩ := h caller pending
  rcases nr with nr | nr
  · exact (h0 nr).elim
  · exact (h19 nr).elim

/-- The task is not current: both facts hold vacuously. -/
theorem UserReady.of_not_current {s : KernelState} {tid : Tid}
    (h : s.external.current ≠ some tid) : UserReady s tid :=
  fun cur => (h cur).elim

theorem PendingReadOpen.of_not_current {s : KernelState} {tid : Tid}
    (h : s.external.current ≠ some tid) : PendingReadOpen s tid := by
  apply PendingReadOpen.of_none
  simp only [KernelData.pendingSyscall?, Option.bind_eq_bind]
  cases s.external.taskAt? tid <;> simp [h]

/-- A task in the user phase has no pending syscall. -/
theorem pendingSyscall_none_of_user {k : KernelData} {tid : Tid} {task : Task}
    (found : k.task? tid = some task) (user : task.phase = .user) : k.pendingSyscall? tid = none := by
  have present : (k.task? tid).isSome = true := by rw [found]; rfl
  have entry : ∀ ref : KernelData.TaskAt k tid, ref.task.phase.syscallEntry? = none := by
    intro ref
    have : ref.task = task := by simp only [KernelData.TaskAt.task, found, Option.get_some]
    rw [this, user]; rfl
  have at_ : k.taskAt? tid = some ⟨present⟩ := by simp only [KernelData.taskAt?, present, dite_true]
  unfold KernelData.pendingSyscall?
  rw [at_]
  simp only [Option.bind_eq_bind]
  split
  · show (if pending : (KernelData.TaskAt.task ⟨present⟩).phase.syscallEntry?.isSome = true then _ else none) = none
    rw [dite_eq_right_iff]
    intro pending
    rw [entry] at pending
    cases pending
  · rfl

/-- The task runs user code: no pending call, so the read fact holds vacuously. -/
theorem PendingReadOpen.of_user {s : KernelState} {tid : Tid} {task : Task}
    (found : s.external.task? tid = some task) (user : task.phase = .user) : PendingReadOpen s tid :=
  PendingReadOpen.of_none (pendingSyscall_none_of_user found user)

theorem phase_eq_syscall_get {p : Task.Phase} (h : p.syscallEntry?.isSome = true) :
    p = .syscall (p.syscallEntry?.get h) := by
  cases p <;> first | rfl | exact (Bool.false_ne_true h).elim

/-- A pending syscall belongs to the current task, in the `syscall` phase with that entry. -/
theorem pendingSyscall_phase {k : KernelData} {tid : Tid} (caller : KernelData.PendingSyscall k tid) :
    k.current = some tid ∧ ∃ task, k.task? tid = some task ∧ task.phase = .syscall caller.entry := by
  obtain ⟨⟨present⟩, selected, pending⟩ := caller
  exact ⟨selected, (k.task? tid).get present, (Option.some_get present).symm,
    phase_eq_syscall_get pending⟩

/-- Nothing is pending: the call fact holds vacuously. -/
theorem PendingCallAllowed.of_none {s : KernelState} {tid : Tid}
    (h : KernelData.PendingSyscall s.external tid → False) : PendingCallAllowed s tid :=
  fun caller => (h caller).elim

/-- The task is not current: nothing of it is pending. -/
theorem PendingCallAllowed.of_not_current {s : KernelState} {tid : Tid}
    (h : s.external.current ≠ some tid) : PendingCallAllowed s tid :=
  PendingCallAllowed.of_none fun caller => h (pendingSyscall_phase caller).1

/-- The task is in no `syscall` phase (it runs user code, is exiting or is staged). -/
theorem PendingCallAllowed.of_not_syscall {s : KernelState} {tid : Tid} {task : Task}
    (found : s.external.task? tid = some task) (phase : ∀ e, task.phase ≠ .syscall e) :
    PendingCallAllowed s tid :=
  PendingCallAllowed.of_none fun caller => by
    obtain ⟨_, t, found', phase'⟩ := pendingSyscall_phase caller
    rw [found] at found'
    cases found'
    exact phase _ phase'

/-- The task runs user code: nothing is pending. -/
theorem PendingCallAllowed.of_user {s : KernelState} {tid : Tid} {task : Task}
    (found : s.external.task? tid = some task) (user : task.phase = .user) : PendingCallAllowed s tid :=
  PendingCallAllowed.of_not_syscall found fun _ h => by rw [user] at h; cases h

/-- The task is not present: nothing is pending. -/
theorem PendingCallAllowed.of_absent {s : KernelState} {tid : Tid}
    (h : s.external.task? tid = none) : PendingCallAllowed s tid :=
  PendingCallAllowed.of_none fun caller => by
    obtain ⟨_, t, found, _⟩ := pendingSyscall_phase caller
    rw [h] at found
    cases found

/-- No task is left: nothing is pending. -/
theorem PendingCallAllowed.of_tasks_empty {s : KernelState} {tid : Tid}
    (h : s.external.tasks.isEmpty = true) : PendingCallAllowed s tid := by
  apply PendingCallAllowed.of_absent
  cases found : s.external.task? tid with
  | none => rfl
  | some t =>
    exfalso
    have mem : tid ∈ s.external.tasks := by
      simpa [KernelData.task?] using congrArg Option.isSome found
    first
      | exact Std.TreeMap.not_mem_of_isEmpty h mem
      | exact (Std.TreeMap.isEmpty_iff_forall_not_mem.mp h) tid mem

/-- The per-state facts every live state of the game has. -/
structure StateFacts (s : KernelState) (tid : Tid) : Prop where
  ready : UserReady s tid
  reads : PendingReadOpen s tid
  calls : PendingCallAllowed s tid

/-- Readiness mid-REP gives the machine facts `Step` needs. -/
theorem readyCore_of_midRep {s : KernelState} (h : LinuxUserProofs.ReadyMidRepAt 0 true s) :
    X86Proofs.ReadyToStepCore s :=
  letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings 0
  letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := true)⟩
  letI : X86.Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := LinuxUserProofs.memoryModel 0 true
  X86Proofs.ReadyMidRep.readyToStepCore (s := s) h

open X86Proofs.VM LinuxUserProofs.VM in
/-- A lifted thread running user code: the machine is ready to step and nothing is pending. -/
theorem StateFacts.of_running {img : Image KernelData} {K : LinuxUserProofs.VM.Knows}
    {L : LinuxUserProofs.VM.Lifting img K} {x : LinuxUserProofs.VM.State img} {tid : Tid}
    {th : Thread KernelData} (agree : LinuxUserProofs.VM.Agrees L x)
    (run : LinuxUserProofs.VM.Running x tid th) : StateFacts x.machine tid := by
  obtain ⟨task, found, user⟩ := run.user
  exact ⟨fun _ _ => readyCore_of_midRep (agree.instrRel run.current run.position found user).ready,
    PendingReadOpen.of_user found user, PendingCallAllowed.of_user found user⟩

/-- The task is not in the user phase; its pending call, if any, names an open descriptor when it
    is `read` or `readv`, and meets the completed-call rules. -/
theorem StateFacts.of_not_user {s : KernelState} {tid : Tid}
    (phase : (s.external.task? tid).map Task.phase ≠ some .user)
    (reads : PendingReadOpen s tid) (calls : PendingCallAllowed s tid) :
    StateFacts s tid :=
  ⟨fun _ user => (phase user).elim, reads, calls⟩

/-- The pending call recorded by a task in the `syscall` phase is that phase's entry. -/
theorem pendingEntry_of_phase {k : KernelData} {tid : Tid} {task : Task} {entry : SyscallEntry}
    (found : k.task? tid = some task) (phase : task.phase = .syscall entry)
    (caller : KernelData.PendingSyscall k tid) : caller.entry = entry := by
  obtain ⟨⟨present⟩, selected, pending⟩ := caller
  have same : KernelData.TaskAt.task (s := k) (tid := tid) ⟨present⟩ = task := by
    simp only [KernelData.TaskAt.task, found, Option.get_some]
  have key : ∀ (o : Option SyscallEntry) (h : o.isSome = true), o = some entry → o.get h = entry := by
    rintro _ _ rfl; rfl
  exact key _ _ (by show (KernelData.TaskAt.task ⟨present⟩).phase.syscallEntry? = _; rw [same, phase]; rfl)

/-- The read fact for a task in the `syscall` phase, from that phase's entry. -/
theorem PendingReadOpen.of_syscall {s : KernelState} {tid : Tid} {task : Task} {entry : SyscallEntry}
    (found : s.external.task? tid = some task) (phase : task.phase = .syscall entry)
    (reads : (Engine.syscallNumber entry.context).toNat = 0 ∨
        (Engine.syscallNumber entry.context).toNat = 19 →
      ∃ f, descriptorFile? s tid ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat = some f) :
    PendingReadOpen s tid := by
  intro caller _ nr
  rw [pendingEntry_of_phase found phase caller] at nr ⊢
  exact reads nr

/-- The call fact for a task in the `syscall` phase, from that phase's entry. -/
theorem PendingCallAllowed.of_syscall {s : KernelState} {tid : Tid} {task : Task} {entry : SyscallEntry}
    (found : s.external.task? tid = some task) (phase : task.phase = .syscall entry)
    (calls : CallArgsOk s (Engine.syscallNumber entry.context).toNat (Engine.syscallArguments entry.context)) :
    PendingCallAllowed s tid := by
  intro caller
  rw [pendingEntry_of_phase found phase caller]
  exact calls

/-- A task in the `syscall` phase: not ready-relevant, and the read and call facts reduce to its
    entry. -/
theorem StateFacts.of_syscall {s : KernelState} {tid : Tid} {task : Task} {entry : SyscallEntry}
    (found : s.external.task? tid = some task) (phase : task.phase = .syscall entry)
    (reads : (Engine.syscallNumber entry.context).toNat = 0 ∨
        (Engine.syscallNumber entry.context).toNat = 19 →
      ∃ f, descriptorFile? s tid ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat = some f)
    (calls : CallArgsOk s (Engine.syscallNumber entry.context).toNat
      (Engine.syscallArguments entry.context)) :
    StateFacts s tid := by
  refine ⟨fun _ user => ?_, PendingReadOpen.of_syscall found phase reads,
    PendingCallAllowed.of_syscall found phase calls⟩
  rw [found] at user
  simp only [Option.map_some, phase, Option.some.injEq, reduceCtorEq] at user

/-- The number the engine reads from RAX is the low half `callNumber` keeps. -/
theorem syscallNumber_toNat_of_call {context : Machine.ThreadContext} {regs}
    (h : context.get .rax &&& 0xffffffff = LinuxUserProofs.VM.callNumber regs) :
    (Engine.syscallNumber context).toNat = (LinuxUserProofs.VM.callNumber regs).toNat := by
  rw [← h]
  simp only [Engine.syscallNumber, BitVec.toNat_setWidth, BitVec.toNat_and]
  rw [show BitVec.toNat (4294967295 : BitVec 64) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

open X86Proofs.VM LinuxUserProofs.VM in
/-- The read fact at a lifted pending call, from the call's registers. -/
theorem PendingReadOpen.of_pendingCall {img : Image KernelData} {x : LinuxUserProofs.VM.State img}
    {tid f site cont stk regs} (pend : PendingCall x tid f site cont stk regs)
    (reads : (callNumber regs).toNat = 0 ∨ (callNumber regs).toNat = 19 →
      ∃ file, descriptorFile? x.machine tid ((callArguments regs).arg1.setWidth 32).toNat = some file) :
    PendingReadOpen x.machine tid := by
  obtain ⟨task, e, found, phase, nr, args, -⟩ := pend.entry
  refine PendingReadOpen.of_syscall found phase fun hnr => ?_
  rw [args]
  rw [syscallNumber_toNat_of_call nr] at hnr
  exact reads hnr

open X86Proofs.VM LinuxUserProofs.VM in
/-- The call fact at a lifted pending call, from the call's registers. -/
theorem PendingCallAllowed.of_pendingCall {img : Image KernelData} {x : LinuxUserProofs.VM.State img}
    {tid f site cont stk regs} (pend : PendingCall x tid f site cont stk regs)
    (calls : CallArgsOk x.machine (callNumber regs).toNat (callArguments regs)) :
    PendingCallAllowed x.machine tid := by
  obtain ⟨task, e, found, phase, nr, args, -⟩ := pend.entry
  refine PendingCallAllowed.of_syscall found phase ?_
  rw [args, syscallNumber_toNat_of_call nr]
  exact calls

open X86Proofs.VM LinuxUserProofs.VM in
/-- A lifted pending call: the read and call facts reduce to the call's registers. -/
theorem StateFacts.of_pendingCall {img : Image KernelData} {x : LinuxUserProofs.VM.State img}
    {tid f site cont stk regs} (pend : PendingCall x tid f site cont stk regs)
    (reads : (callNumber regs).toNat = 0 ∨ (callNumber regs).toNat = 19 →
      ∃ file, descriptorFile? x.machine tid ((callArguments regs).arg1.setWidth 32).toNat = some file)
    (calls : CallArgsOk x.machine (callNumber regs).toNat (callArguments regs)) :
    StateFacts x.machine tid := by
  obtain ⟨task, e, found, phase, -⟩ := pend.entry
  exact StateFacts.of_not_user (by rw [found]; simp [phase]) (PendingReadOpen.of_pendingCall pend reads)
    (PendingCallAllowed.of_pendingCall pend calls)

open X86Proofs.VM LinuxUserProofs.VM in
/-- The read fact at a lifted pending call other than `read` or `readv`. -/
theorem PendingReadOpen.of_pendingCall_other {img : Image KernelData} {x : LinuxUserProofs.VM.State img}
    {tid f site cont stk regs} (pend : PendingCall x tid f site cont stk regs)
    (nr : (callNumber regs).toNat ≠ 0 ∧ (callNumber regs).toNat ≠ 19) : PendingReadOpen x.machine tid :=
  PendingReadOpen.of_pendingCall pend fun h => (h.elim nr.1 nr.2).elim

open X86Proofs.VM LinuxUserProofs.VM in
/-- A lifted pending call other than `read` or `readv`. -/
theorem StateFacts.of_pendingCall_other {img : Image KernelData} {x : LinuxUserProofs.VM.State img}
    {tid f site cont stk regs} (pend : PendingCall x tid f site cont stk regs)
    (nr : (callNumber regs).toNat ≠ 0 ∧ (callNumber regs).toNat ≠ 19)
    (calls : CallArgsOk x.machine (callNumber regs).toNat (callArguments regs)) :
    StateFacts x.machine tid :=
  StateFacts.of_pendingCall pend (fun h => (h.elim nr.1 nr.2).elim) calls

/-- A state ready at an instruction boundary has a user task current and is ready to step; the
    read and call facts hold for every task, current or not. -/
theorem StateFacts.of_engineReady {code} {s : KernelState} (h : LinuxUserProofs.EngineReady code s)
    (tid : Tid) : StateFacts s tid := by
  obtain ⟨cur, task, hc, found, user, -⟩ := h.user
  by_cases same : cur = tid
  · subst same
    exact ⟨fun _ _ => readyCore_of_midRep (h.ready 0 true), PendingReadOpen.of_user found user,
      PendingCallAllowed.of_user found user⟩
  · have other : s.external.current ≠ some tid := by rw [hc]; simpa using same
    exact ⟨fun _ _ => readyCore_of_midRep (h.ready 0 true), PendingReadOpen.of_not_current other,
      PendingCallAllowed.of_not_current other⟩

open X86Proofs.VM LinuxUserProofs in
/-- A thread related to the machine at an instruction boundary (`ThreadRel`). -/
theorem StateFacts.of_threadRel {img : Image KernelData} {G : Image.Instrs engineMachine img}
    {base : Nat} {t : Thread KernelData} {s : KernelState} (rel : ThreadRel G base t s) (tid : Tid) :
    StateFacts s tid :=
  StateFacts.of_engineReady rel.ready tid

/-- The task is not current: every fact holds vacuously. -/
theorem StateFacts.of_not_current {s : KernelState} {tid : Tid}
    (h : s.external.current ≠ some tid) : StateFacts s tid :=
  ⟨UserReady.of_not_current h, PendingReadOpen.of_not_current h, PendingCallAllowed.of_not_current h⟩

/-! ### Supplying the read and call facts

Helpers for the sites that know the read or call fact as a whole (from their frame), from a
pending call's registers, or from a `syscall`-phase entry. -/

open X86Proofs.VM LinuxUserProofs.VM in
/-- A lifted pending call whose read and call facts are given whole. -/
theorem StateFacts.of_pendingCall_reads {img : Image KernelData} {x : LinuxUserProofs.VM.State img}
    {tid f site cont stk regs} (pend : PendingCall x tid f site cont stk regs)
    (reads : PendingReadOpen x.machine tid) (calls : PendingCallAllowed x.machine tid) :
    StateFacts x.machine tid := by
  obtain ⟨task, e, found, phase, -⟩ := pend.entry
  exact StateFacts.of_not_user (by rw [found]; simp [phase]) reads calls

/-- A task in the `syscall` phase whose entry is neither `read` nor `readv`. -/
theorem StateFacts.of_syscall_other {s : KernelState} {tid : Tid} {task : Task} {entry : SyscallEntry}
    (found : s.external.task? tid = some task) (phase : task.phase = .syscall entry)
    (nr : (Engine.syscallNumber entry.context).toNat ≠ 0 ∧
      (Engine.syscallNumber entry.context).toNat ≠ 19)
    (calls : CallArgsOk s (Engine.syscallNumber entry.context).toNat
      (Engine.syscallArguments entry.context)) : StateFacts s tid :=
  StateFacts.of_syscall found phase (fun h => (h.elim nr.1 nr.2).elim) calls

/-- The number the engine reads, as the low 32 bits of RAX. -/
theorem syscallNumber_toNat_eq (context : Machine.ThreadContext) :
    (Engine.syscallNumber context).toNat = (context.get .rax &&& 0xffffffff).toNat := by
  simp only [Engine.syscallNumber, BitVec.toNat_setWidth, BitVec.toNat_and]
  rw [show BitVec.toNat (4294967295 : BitVec 64) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The read fact holds once the state is known not to have the task in the user phase and
    the facts are already known elsewhere; for exits: a task that is not present. -/
theorem PendingReadOpen.of_absent {s : KernelState} {tid : Tid}
    (h : s.external.task? tid = none) : PendingReadOpen s tid := by
  apply PendingReadOpen.of_none
  simp only [KernelData.pendingSyscall?, KernelData.taskAt?, h, Option.isSome_none,
    Bool.false_eq_true, dite_false, Option.bind_eq_bind, Option.bind_none]

open LinuxUserProofs.VM in
/-- A call made with a known number: the read fact reduces to that number and the call's
    arguments. -/
theorem PendingReadOpen.of_madeCall {s : KernelState} {tid : Tid} {number : BitVec 64}
    {P : Syscalls.RawArguments → Prop} (made : MadeCall s number P)
    (reads : number.toNat = 0 ∨ number.toNat = 19 → ∀ args, P args →
      ∃ f, descriptorFile? s tid (args.arg1.setWidth 32).toNat = some f) : PendingReadOpen s tid := by
  intro caller pending nr
  obtain ⟨t, ref, lookup, num, args⟩ := made
  obtain rfl : t = tid := Option.some.inj (ref.selected.symm.trans caller.selected)
  rw [lookup] at pending
  cases pending
  rw [num] at nr
  exact reads nr _ args

open LinuxUserProofs.VM in
/-- A call made with a number other than `read` or `readv`. -/
theorem PendingReadOpen.of_madeCall_other {s : KernelState} {tid : Tid} {number : BitVec 64}
    {P : Syscalls.RawArguments → Prop} (made : MadeCall s number P)
    (nr : number.toNat ≠ 0 ∧ number.toNat ≠ 19) : PendingReadOpen s tid :=
  PendingReadOpen.of_madeCall made fun h => (h.elim nr.1 nr.2).elim

/-- A descriptor of the current task's table whose description is present: `descriptorFile?`
    finds that description. -/
theorem descriptorFile_of_context {s : KernelState} {tid : Tid} {table : FileTable}
    (cur : s.external.current = some tid) (selected : s.external.currentFileTable? = some table)
    (d : Syscalls.Files.DescriptorContext s.external table) :
    descriptorFile? s tid d.descriptor = some d.openFile := by
  unfold KernelData.currentFileTable? KernelData.currentTask? at selected
  rw [cur, Option.bind_some] at selected
  unfold descriptorFile?
  cases h : s.external.task? tid with
  | none => rw [h] at selected; cases selected
  | some task =>
    rw [h, Option.bind_some] at selected
    simp only [Option.bind_eq_bind, Option.bind_some, selected, d.descriptorPresent,
      d.openFilePresent]

/-- The task is in no `syscall` phase (it is exiting or staged): nothing is pending. -/
theorem PendingReadOpen.of_not_syscall {s : KernelState} {tid : Tid} {task : Task}
    (found : s.external.task? tid = some task) (phase : ∀ e, task.phase ≠ .syscall e) :
    PendingReadOpen s tid := by
  intro caller _ _
  obtain ⟨_, t, found', phase'⟩ := pendingSyscall_phase caller
  rw [found] at found'
  cases found'
  exact (phase _ phase').elim

open LinuxUserProofs.VM in
/-- A call made with a known number: the call fact reduces to that number and the call's
    arguments. -/
theorem PendingCallAllowed.of_madeCall {s : KernelState} {tid : Tid} {number : BitVec 64}
    {P : Syscalls.RawArguments → Prop} (made : MadeCall s number P)
    (calls : ∀ args, P args → CallArgsOk s number.toNat args) : PendingCallAllowed s tid := by
  intro caller
  obtain ⟨t, ref, lookup, num, args⟩ := made
  obtain rfl : t = tid := Option.some.inj (ref.selected.symm.trans caller.selected)
  obtain rfl : ref = caller := by
    obtain ⟨⟨_⟩, _, _⟩ := ref
    obtain ⟨⟨_⟩, _, _⟩ := caller
    rfl
  rw [num]
  exact calls _ args

/-- A call other than `open`: the rules are `argsOk` alone. -/
theorem CallArgsOk.of_argsOk {s : KernelState} {number : Nat} {args : Syscalls.RawArguments}
    (ok : ProvableZdr.Spec.Llama2c.argsOk number args = true)
    (notOpen : number ≠ ProvableZdr.Spec.Llama2c.SYS_open) : CallArgsOk s number args :=
  ⟨ok, fun h => (notOpen h).elim⟩

/-- The tty register rules (`ttyArgsOk`) imply the engine's (`argsOk`): they differ only in
    `lseek`, where the engine also allows stdin. -/
theorem argsOk_of_ttyArgsOk {n : Nat} {a : Syscalls.RawArguments}
    (h : ProvableZdr.Spec.Llama2c.ttyArgsOk n a = true) : ProvableZdr.Spec.Llama2c.argsOk n a = true := by
  by_cases h8 : n = 8
  · subst h8
    change (a.arg1 == 3 && a.arg2 == 0 && (a.arg3 == ProvableZdr.Spec.Llama2c.SEEK_CUR ||
      a.arg3 == ProvableZdr.Spec.Llama2c.SEEK_END)) = true at h
    change ((a.arg1 == 3 && a.arg2 == 0 && (a.arg3 == ProvableZdr.Spec.Llama2c.SEEK_CUR ||
      a.arg3 == ProvableZdr.Spec.Llama2c.SEEK_END)) ||
      (a.arg1 == 0 && a.arg3 == ProvableZdr.Spec.Llama2c.SEEK_CUR)) = true
    exact Bool.or_eq_true_iff.mpr (.inl h)
  · have heq : ProvableZdr.Spec.Llama2c.argsOk n a = ProvableZdr.Spec.Llama2c.ttyArgsOk n a := by
      unfold ProvableZdr.Spec.Llama2c.argsOk ProvableZdr.Spec.Llama2c.ttyArgsOk
      have h8a : n ≠ ProvableZdr.Spec.Llama2c.SYS_lseek := h8
      simp only [h8a, ↓reduceIte]
    rw [heq]; exact h

/-- A call other than `open` whose registers meet the tty rules meets the completed-call rules. -/
theorem CallArgsOk.of_ttyArgsOk {s : KernelState} {n : Nat} {a : Syscalls.RawArguments}
    (h : ProvableZdr.Spec.Llama2c.ttyArgsOk n a = true)
    (notOpen : n ≠ ProvableZdr.Spec.Llama2c.SYS_open) : CallArgsOk s n a :=
  CallArgsOk.of_argsOk (argsOk_of_ttyArgsOk h) notOpen

end ProvableZdr.Llama2c.Composition
