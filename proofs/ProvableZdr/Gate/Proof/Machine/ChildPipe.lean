import ProvableZdr.Gate.Proof.Machine.ChildInstall

/-! # `pipe2` (293): PID 1 installs two new descriptions

Only PID 1 issues `pipe2`. Each end is a new description under a new descriptor of PID 1's own
table (`KernelData.installOpenFile`), close-on-exec by the call's flags (`Pid1OpenFlagsCloexec`).
The new identity is one no descriptor of any table names (`descriptor_ne_freshOpenFile`), and no
child shares PID 1's table (`ChildFds.own`), so the children's clauses read what they read
before. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

namespace Walk

/-- `op` touches no task: every successful run is `Quiet`. -/
def Quiets {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx last v}, op.run ctx = .ok (v, last) → Quiet ctx.kernel last.kernel

theorem Reads.quiets {α : Type} {op : SysM α} (reads : Reads op) : Quiets op := by
  intro ctx last v ran
  rw [reads ran]
  exact .refl _

/-- Carried from an earlier kernel: `op` keeps `Quiet origin`. -/
def QuietFrom (origin : KernelData) {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx last v}, Quiet origin ctx.kernel → op.run ctx = .ok (v, last) → Quiet origin last.kernel

namespace QuietFrom

theorem of_reads {k : KernelData} {α : Type} {op : SysM α} (reads : Reads op) : QuietFrom k op := by
  intro ctx last v prior ran
  rw [reads ran]
  exact prior

theorem seq {k : KernelData} {α β : Type} {op : SysM α} {f : α → SysM β}
    (first : QuietFrom k op) (next : ∀ v, QuietFrom k (f v)) : QuietFrom k (op >>= f) := by
  intro ctx last value prior ran
  obtain ⟨v, mid, read, rest⟩ := run_bind_ok ran
  exact next v (first prior read) rest

theorem getContext {k : KernelData} {α : Type} (f : Context → SysM α)
    (next : ∀ ctx, Quiet k ctx.kernel → QuietFrom k (f ctx)) : QuietFrom k (get >>= f) :=
  fun {ctx _ _} prior ran =>
    next ctx prior prior (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

theorem set {k u : KernelData} (frame : Quiet k u) : QuietFrom k (setKernel u) := by
  rintro _ _ _ _ ⟨⟩; exact frame

theorem branch {k : KernelData} {α : Type} (c : Prop) [Decidable c] (yes no : SysM α)
    (left : QuietFrom k yes) (right : QuietFrom k no) : QuietFrom k (if c then yes else no) := by
  split <;> assumption

theorem quiets {α : Type} {op : SysM α} (carried : ∀ k, QuietFrom k op) : Quiets op :=
  fun {ctx _ _} ran => carried ctx.kernel (.refl _) ran

end QuietFrom

theorem Reads.fault (count reachable : Nat) : Reads (checkShortCopyFault count reachable) := by
  unfold checkShortCopyFault
  repeat' reads_step

/-- One structural step of a quiet walk carried from an earlier kernel. -/
macro "quiet_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Walk.QuietFrom.of_reads Walk.Reads.space
  | with_reducible exact Walk.QuietFrom.of_reads Walk.Reads.answer
  | with_reducible apply Walk.QuietFrom.of_reads (Walk.Reads.ret _)
  | with_reducible apply Walk.QuietFrom.of_reads (Walk.Reads.stop _)
  | with_reducible apply Walk.QuietFrom.of_reads (Walk.Reads.access ..)
  | with_reducible apply Walk.QuietFrom.of_reads (Walk.Reads.fault ..)
  | with_reducible refine Walk.QuietFrom.getContext _ (fun _ saved => ?_)
  | with_reducible apply Walk.QuietFrom.branch
  | with_reducible refine Walk.QuietFrom.seq ?_ (fun _ => ?_)
  | split)

/-- A copy to user memory touches no task. -/
theorem Quiets.write (addr : BitVec 64) (bytes : List UInt8) (full : Bool) :
    Quiets (writeUserBytes addr bytes full) := by
  apply QuietFrom.quiets
  intro k
  unfold writeUserBytes writeUserBytesWithCount writeUserBytesEnd
  repeat' first
    | (apply QuietFrom.set; exact Quiet.trans (by assumption) (Quiet.copy (by assumption)))
    | quiet_step

theorem Reads.reservation (table : FileTable) (limit : Nat) (ceiling : Option Nat) (minimum : Nat) :
    Reads (LinuxUser.Syscalls.Files.DescriptorReservationChoice.read table limit ceiling minimum) := by
  unfold LinuxUser.Syscalls.Files.DescriptorReservationChoice.read
  repeat' reads_step

/-- lean-x86: `pipe2` first reads an optional leading `ENFILE`/`ENOMEM` answer
(`Pipe.Allocation.read`). -/
theorem Reads.allocation : Reads LinuxUser.Syscalls.Pipe.Allocation.read := by
  have discarded : Reads (discard readAnswer : SysM PUnit) := by
    rintro ⟨k, answers, events, failed, cpu⟩ _ _ ran
    cases answers <;> cases ran; rfl
  unfold LinuxUser.Syscalls.Pipe.Allocation.read readLeadingError? peekError? peekAnswer?
  repeat' first | with_reducible exact discarded | reads_step

end Walk

/-! ## A new description under a close-on-exec descriptor of PID 1 -/

theorem openFiles_installOpenFile (k : KernelData) (table : FileTableId) (fd : DescriptorNumber)
    (file : OpenFile) (flag : Bool) (id : OpenFileId) :
    (k.installOpenFile table fd file flag).openFiles.openFiles.get? id =
      if id = k.freshOpenFile then some file else k.openFiles.openFiles.get? id := by
  simp only [KernelData.installOpenFile, KernelData.modifyFileTable, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_insert]
  by_cases same : id = k.freshOpenFile
  · subst same
    simp [Std.ReflCmp.compare_self]
  · have ne : compare k.freshOpenFile id ≠ .eq := fun eq => same (Nat.compare_eq_eq.mp eq).symm
    simp [ne, same]

namespace Installs
open LinuxUser.Syscalls.Files Walk Transfers

/-- PID 1 installs a new description under a close-on-exec descriptor of its own table. -/
theorem Fields.installed {s : KernelState} {k : KernelData} (fields : Fields s k) {init : Task}
    (found : k.task? pid1 = some init) (fd : DescriptorNumber) (file : OpenFile) :
    Fields s (k.installOpenFile init.fileTable fd file true) := by
  have fresh {id : FileTableId} {table : FileTable} {x : DescriptorNumber} {entry : DescriptorEntry}
      (tabled : k.fileTable? id = some table) (slot : table.descriptors.get? x = some entry) :
      entry.openFileId ≠ k.freshOpenFile :=
    LinuxUserProofs.VM.descriptor_ne_freshOpenFile tabled slot
  have slot_of {id : FileTableId} {after : FileTable} {x : DescriptorNumber}
      {entry : DescriptorEntry}
      (tabled : (k.installOpenFile init.fileTable fd file true).fileTable? id = some after)
      (slot : after.descriptors.get? x = some entry) :
      (∃ before, k.fileTable? id = some before ∧ before.descriptors.get? x = some entry) ∨
        (id = init.fileTable ∧ entry.closeOnExec = true) := by
    change (k.modifyFileTable init.fileTable
      (·.insert fd ⟨k.freshOpenFile, true⟩)).fileTable? id = some after at tabled
    rw [fileTable?_modifyFileTable] at tabled
    split at tabled
    · rename_i same
      subst same
      obtain ⟨before, was, rfl⟩ := Option.map_eq_some_iff.mp tabled
      rw [descriptors_insert] at slot
      split at slot
      · cases slot
        exact .inr ⟨rfl, rfl⟩
      · exact .inl ⟨before, was, slot⟩
    · exact .inl ⟨after, tabled, slot⟩
  have opened_of {entry : DescriptorEntry} {f : OpenFile} (ne : entry.openFileId ≠ k.freshOpenFile)
      (opened : (k.installOpenFile init.fileTable fd file true).openFiles.openFiles.get?
        entry.openFileId = some f) : k.openFiles.openFiles.get? entry.openFileId = some f := by
    rw [openFiles_installOpenFile, if_neg ne] at opened
    exact opened
  have readyKept : ReadyKept k (k.installOpenFile init.fileTable fd file true) := ReadyKept.same
  refine ⟨gate_of_same (s := {s with external := k}) fields.gate rfl rfl rfl,
    ⟨?_, ?_, ?_, fields.fds.own⟩, fields.rseq, readyKept fields.ready⟩
  · intro task tbl x entry taskFound tabled slot opened
    rcases slot_of tabled slot with ⟨before, was, prior⟩ | ⟨_, closes⟩
    · obtain ⟨f, live⟩ := Option.isSome_iff_exists.mp opened
      exact fields.fds.parent task before x entry taskFound was prior
        (by rw [opened_of (fresh was prior) live]; rfl)
    · exact closes
  · intro tid task tbl x entry f kid taskFound exe tabled slot opened
    rcases slot_of tabled slot with ⟨before, was, prior⟩ | ⟨same, _⟩
    · exact fields.fds.gate tid task before x entry f kid taskFound exe was prior
        (opened_of (fresh was prior) opened)
    · exact (fields.fds.own tid task init kid taskFound found same).elim
  · intro tid x f kid engine held
    simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at held
    obtain ⟨task, taskFound, tbl, tabled, entry, slot, opened⟩ := held
    rcases slot_of tabled slot with ⟨before, was, prior⟩ | ⟨same, _⟩
    · refine fields.fds.engine tid x f kid engine ?_
      simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff]
      exact ⟨task, taskFound, before, was, entry, prior, opened_of (fresh was prior) opened⟩
    · exact (fields.fds.own tid task init kid taskFound found same).elim

/-- What `pipe2` leaves: nothing a task can see, or two new descriptions under descriptors of the
caller's table and a new pipe. -/
def Piped (k u : KernelData) (flag : Bool) : Prop :=
  Quiet k u ∨ ∃ mid caller fd1 fd2 f1 f2 pipes, Quiet k mid ∧ mid.currentTask? = some caller ∧
    u = { (mid.installOpenFile caller.fileTable fd1 f1 flag).installOpenFile caller.fileTable
      fd2 f2 flag with pipes := pipes }

private def Lands (k : KernelData) (flag : Bool) (op : SysM (BitVec 64)) : Prop :=
  ∀ {ctx last v}, Quiet k ctx.kernel → op.run ctx = .ok (v, last) → Piped k last.kernel flag

private theorem Lands.seq {k : KernelData} {flag : Bool} {α : Type} {op : SysM α}
    {f : α → SysM (BitVec 64)} (first : Quiets op) (rest : ∀ x, Lands k flag (f x)) :
    Lands k flag (op >>= f) := by
  intro ctx last v prior ran
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  exact rest x (prior.trans (first left)) right

private theorem Lands.ret {k : KernelData} {flag : Bool} (v : BitVec 64) :
    Lands k flag (pure v) := by
  rintro _ _ _ prior ⟨⟩; exact .inl prior

private theorem Lands.stop {k : KernelData} {flag : Bool} (err : Stop) :
    Lands k flag (throw err) := by
  rintro _ _ _ _ ⟨⟩

private theorem Lands.abort {k : KernelData} {flag : Bool} {α : Type} (err : Stop)
    (f : α → SysM (BitVec 64)) : Lands k flag ((throw err : SysM α) >>= f) := by
  rintro _ _ _ _ ⟨⟩

private theorem Lands.branch {k : KernelData} {flag : Bool} (c : Prop) [Decidable c]
    (yes no : SysM (BitVec 64)) (left : Lands k flag yes) (right : Lands k flag no) :
    Lands k flag (if c then yes else no) := by
  split <;> assumption

private theorem Lands.install {k : KernelData} {flag : Bool} {f : Task → SysM (BitVec 64)}
    (rest : ∀ caller, ∀ {ctx last v}, ctx.kernel.currentTask? = some caller →
      Quiet k ctx.kernel → (f caller).run ctx = .ok (v, last) → Piped k last.kernel flag) :
    Lands k flag (getCurrentTask >>= f) := by
  intro ctx last v prior ran
  obtain ⟨caller, mid, got, tail⟩ := run_bind_ok ran
  obtain ⟨same, found⟩ := run_getCurrentTask got
  rw [same] at tail
  exact rest caller found prior tail

set_option maxHeartbeats 1600000 in
theorem pipe_run (fildes : BitVec 64) (flags : BitVec 32) {ctx last : Context} {v : BitVec 64}
    (ran : (Pipe.create fildes flags).run ctx = .ok (v, last)) :
    Piped ctx.kernel last.kernel (flags &&& OpenFlags.O_CLOEXEC != 0) := by
  refine (?_ : Lands ctx.kernel _ (Pipe.create fildes flags)) (.refl _) ran
  clear ran
  unfold Pipe.create
  repeat' (try dsimp only) <;> first
    | with_reducible refine Lands.seq (Reads.quiets Reads.allocation) (fun _ => ?_)
    | with_reducible refine Lands.seq (Reads.quiets Reads.table) (fun _ => ?_)
    | with_reducible refine Lands.seq (Reads.quiets (Reads.limit _)) (fun _ => ?_)
    | with_reducible refine Lands.seq (Reads.quiets Reads.getState) (fun _ => ?_)
    | with_reducible refine Lands.seq (Reads.quiets Reads.answer) (fun _ => ?_)
    | with_reducible refine Lands.seq (Reads.quiets (Reads.reservation ..)) (fun _ => ?_)
    | with_reducible refine Lands.seq (Quiets.write ..) (fun _ => ?_)
    | with_reducible apply Lands.ret
    | with_reducible apply Lands.stop
    | with_reducible apply Lands.abort
    | with_reducible apply Lands.branch
    | split
  all_goals
    refine Lands.install (fun caller => ?_)
    intro ctx last v found prior ran
    have tail := run_get_bind ran
    try dsimp only at tail
    simp only [List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind] at tail
    obtain ⟨_, c1, first, tail⟩ := run_bind_ok tail
    cases first
    obtain ⟨_, c2, second, tail⟩ := run_bind_ok tail
    cases second
    obtain ⟨_, c3, third, tail⟩ := run_bind_ok tail
    cases third
    cases tail
    exact .inr ⟨ctx.kernel, caller, _, _, _, _, _, prior, found, rfl⟩

/-- The fields after PID 1's `pipe2` with `O_CLOEXEC`. -/
theorem Fields.piped {s : KernelState} {k u : KernelData} (fields : Fields s k)
    (current : k.current = some pid1) {flag : Bool} (cloexec : flag = true)
    (piped : Piped k u flag) : Fields s u := by
  subst cloexec
  rcases piped with quiet | ⟨mid, caller, fd1, fd2, f1, f2, pipes, quiet, found, rfl⟩
  · exact fields.handled (.of_quiet quiet)
  · have atMid := fields.handled (.of_quiet quiet)
    have selected : mid.current = some pid1 := quiet.current.trans current
    have init : mid.task? pid1 = some caller := by
      simpa only [KernelData.currentTask?, selected, Option.bind_some] using found
    have first := Fields.installed atMid init fd1 f1
    have second := Fields.installed first (k := mid.installOpenFile caller.fileTable fd1 f1 true)
      init fd2 f2
    exact second.handled (.of_quiet Quiet.same)

/-- A handler body under a fact of the kernel that stack growth keeps, with a result read off the
last kernel. -/
theorem retry_fields {α : Type} {P Q : KernelData → Prop} {body : SysM α}
    (grows : ∀ k id start count permissions kind, P k →
      P (StackGrowth.grow k id start count permissions kind))
    (keep : ∀ {ctx last v}, P ctx.kernel → body.run ctx = .ok (v, last) → Q last.kernel)
    {ctx last : Context} {v : α} (holds : P ctx.kernel)
    (ran : (growingStacks body).run ctx = .ok (v, last)) : Q last.kernel := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran holds
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · exact ih _ (grows _ _ _ _ _ _ holds) _ ran
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      refine @keep _ mid val ?_ accepted
      exact holds
    · contradiction

end Installs

namespace Handlers
open Walk Installs

/-- `pipe2` (293), issued by PID 1 with `O_CLOEXEC`. -/
theorem pipe2 {s : KernelState} {raw answers cpu r} (gate : ChildGateCalls s) (fds : ChildFdTables s)
    (rseq : NoRseq s) (ready : Files.DeliveryReady s.external)
    (current : s.external.current = some pid1)
    (cloexec : raw.arg2.setWidth 32 &&& LinuxUser.Syscalls.Files.OpenFlags.O_CLOEXEC ≠ 0)
    (ran : Syscalls.execute s.external 293 raw answers cpu = .ok r) :
    Fields s r.kernel ∧ NoRestore r.outcome := by
  refine dispatch_fields (handler := Handler.returning fun raw =>
    growingStacks (Pipe.create raw.arg1 (raw.arg2.setWidth 32))) rfl (fun body => ?_) ran
  obtain ⟨v, inner, good⟩ := returning_run body
  refine ⟨?_, good⟩
  have start : Fields s s.external := ⟨gate, fds, rseq, ready⟩
  refine retry_fields (P := fun k => Fields s k ∧ k.current = some pid1) (Q := Fields s)
    (fun k id start count permissions kind held => ?_) (fun held ran => ?_) ⟨start, current⟩ inner
  · have quiet := Quiet.grow k id start count permissions kind
    exact ⟨held.1.handled (.of_quiet quiet), quiet.current.trans held.2⟩
  · exact Fields.piped held.1 held.2 (bne_iff_ne.mpr cloexec) (pipe_run _ _ ran)

end Handlers

end ProvableZdr.Gate.Proof
