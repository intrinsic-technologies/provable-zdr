import ProvableZdr.Gate.Contracts.Descriptors.Pid1
import ProvableZdr.Gate.Proof.Machine.Child

/-! # `Pid1Fds` across a step that leaves PID 1's descriptor view alone

`Pid1View s u` says `u` shows PID 1 the descriptors `s` did: the task and descriptor tables and the
selected task are the same, every open description is still there with its target (up to the
payload of an epoll instance, which no slot of PID 1 holds), and the two registers the fork clause
reads are unchanged. `Pid1Fds.of_view` carries the whole field across such a step. A network
event is one (`Pid1View.network`). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls
open ProvableZdr.Gate.Contracts.Reply

/-- The same description, up to the payload of an epoll instance. -/
def SameOpenFile (before after : OpenFile) : Prop :=
  after = before ∨ ∃ a b, after.target = .epoll a ∧ before.target = .epoll b

theorem SameOpenFile.eq {before after : OpenFile} (same : SameOpenFile before after)
    (plain : ∀ state, before.target ≠ .epoll state) : after = before := by
  rcases same with eq | ⟨_, b, _, bad⟩
  · exact eq
  · exact (plain b bad).elim

theorem SameOpenFile.eq_of_after {before after : OpenFile} (same : SameOpenFile before after)
    (plain : ∀ state, after.target ≠ .epoll state) : after = before := by
  rcases same with eq | ⟨a, _, bad, _⟩
  · exact eq
  · exact (plain a bad).elim

structure Pid1View (s u : KernelState) : Prop where
  tasks : u.external.tasks = s.external.tasks
  current : u.external.current = s.external.current
  tables : u.external.fileTables = s.external.fileTables
  back : ∀ id after, u.external.openFiles.openFiles.get? id = some after →
    ∃ before, s.external.openFiles.openFiles.get? id = some before ∧ SameOpenFile before after
  forth : ∀ id before, s.external.openFiles.openFiles.get? id = some before →
    ∃ after, u.external.openFiles.openFiles.get? id = some after ∧ SameOpenFile before after
  rip : u.RIP = s.RIP
  rax : u.regValue .rax = s.regValue .rax

namespace Pid1View

variable {s u : KernelState}

theorem task (view : Pid1View s u) (tid : Tid) : u.external.task? tid = s.external.task? tid := by
  simp only [KernelData.task?, view.tasks]

theorem table (view : Pid1View s u) (id : FileTableId) :
    u.external.fileTable? id = s.external.fileTable? id := by
  simp only [KernelData.fileTable?, view.tables]

theorem descriptorId (view : Pid1View s u) (tid : Tid) (n : Nat) :
    Proof.descriptorId u tid n = Proof.descriptorId s tid n := by
  simp only [Proof.descriptorId, view.task, KernelData.fileTable?, view.tables]

/-- A descriptor of `u` was one of `s`, on the same description up to an epoll payload. -/
theorem held_back (view : Pid1View s u) {tid : Tid} {n : DescriptorNumber} {after : OpenFile}
    (held : descriptorFile? u tid n = some after) :
    ∃ before, descriptorFile? s tid n = some before ∧ SameOpenFile before after := by
  simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at held
  obtain ⟨task, found, tbl, tabled, entry, slot, opened⟩ := held
  obtain ⟨before, prior, same⟩ := view.back _ _ opened
  refine ⟨before, ?_, same⟩
  simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff]
  exact ⟨task, (view.task tid) ▸ found, tbl, (view.table _) ▸ tabled, entry, slot, prior⟩

/-- A descriptor of `s` on a description that is no epoll instance is the same in `u`. -/
theorem held_forth (view : Pid1View s u) {tid : Tid} {n : DescriptorNumber} {before : OpenFile}
    (held : descriptorFile? s tid n = some before)
    (plain : ∀ state, before.target ≠ .epoll state) : descriptorFile? u tid n = some before := by
  simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at held
  obtain ⟨task, found, tbl, tabled, entry, slot, opened⟩ := held
  obtain ⟨after, next, same⟩ := view.forth _ _ opened
  rw [same.eq plain] at next
  simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff]
  exact ⟨task, (view.task tid).symm ▸ found, tbl, (view.table _).symm ▸ tabled, entry, slot, next⟩

theorem slot (view : Pid1View s u) {n : DescriptorNumber} {kind : OpenTarget → Prop}
    (noEpoll : ∀ state, ¬ kind (.epoll state)) (old : Pid1OptionalDescriptor s n kind) :
    Pid1OptionalDescriptor u n kind := by
  cases now : descriptorFile? u pid1 n with
  | none => exact .inl (by rw [now]; rfl)
  | some after =>
    obtain ⟨before, held, same⟩ := view.held_back now
    rcases old with empty | ⟨file, found, good⟩
    · rw [held] at empty
      cases empty
    · obtain rfl : file = before := Option.some.inj (found.symm.trans held)
      have plain : ∀ state, file.target ≠ .epoll state := fun state eq => noEpoll state (eq ▸ good)
      exact .inr ⟨after, now, by rw [same.eq plain]; exact good⟩

theorem «slots» (view : Pid1View s u) (old : Pid1FdsSlots s) : Pid1FdsSlots u := by
  obtain ⟨nsm, sock, model, p3, p4, p5, p6, p7, above⟩ := old
  have pipe : ∀ state, ¬ (∃ id, OpenTarget.epoll state = .pipe id) := by
    rintro _ ⟨_, bad⟩; cases bad
  refine ⟨view.slot ?_ nsm, view.slot ?_ sock, view.slot ?_ model, view.slot pipe p3,
    view.slot pipe p4, view.slot pipe p5, view.slot pipe p6, view.slot pipe p7, ?_⟩
  · rintro _ (bad | bad) <;> cases bad
  · rintro _ ⟨_, bad⟩; cases bad
  · rintro _ (bad | ⟨_, bad⟩) <;> cases bad
  · intro n large
    cases now : descriptorFile? u pid1 n with
    | none => rfl
    | some after =>
      obtain ⟨before, held, _⟩ := view.held_back now
      rw [above n large] at held
      cases held

/-- The target class of a write site reads the kind of the target only. -/
theorem writeTarget {n : DescriptorNumber} {before after : OpenFile}
    (same : SameOpenFile before after) (old : Pid1WriteTargetAt n before.target) :
    Pid1WriteTargetAt n after.target := by
  rcases same with rfl | ⟨a, b, late, early⟩
  · exact old
  · obtain ⟨one, two, pipes, others⟩ := old
    rw [early] at one two pipes
    rw [late]
    refine ⟨fun at1 => ?_, fun at2 => ?_, fun range => ?_, fun _ id bad => by cases bad⟩
    · obtain ⟨_, bad⟩ := one at1; cases bad
    · rcases two at2 with bad | ⟨_, bad⟩ <;> cases bad
    · obtain ⟨_, bad⟩ := pipes range; cases bad

theorem writeView (view : Pid1View s u) {entry : SyscallEntry} {n : DescriptorNumber}
    {ofd : OpenFileId} {target : OpenTarget}
    (old : WriteFdView s entry n ofd target ∧ Pid1WriteTargetAt n target) :
    ∃ ofd target, WriteFdView u entry n ofd target ∧ Pid1WriteTargetAt n target := by
  obtain ⟨⟨⟨file, opened, kind⟩, pending, blocked⟩, good⟩ := old
  obtain ⟨after, next, same⟩ := view.forth _ _ opened
  refine ⟨ofd, after.target, ⟨⟨after, next, rfl⟩, ?_, ?_⟩, writeTarget same (kind ▸ good)⟩
  · intro task found phase
    rw [view.descriptorId]
    exact pending task ((view.task pid1) ▸ found) phase
  · intro task wait found phase
    exact blocked task wait ((view.task pid1) ▸ found) phase

theorem outstanding (view : Pid1View s u) (old : Pid1OutstandingWrite s) :
    Pid1OutstandingWrite u := by
  refine ⟨?_, ?_⟩
  · rintro entry n ⟨task, found, phase, number, arg⟩
    obtain ⟨ofd, target, facts⟩ :=
      old.1 entry n ⟨task, (view.task pid1) ▸ found, phase, number, arg⟩
    exact view.writeView facts
  · rintro entry ⟨task, wait, ofd, found, phase, number, held⟩
    obtain ⟨ofd', target, facts⟩ :=
      old.2 entry ⟨task, wait, ofd, (view.task pid1) ▸ found, phase, number, held⟩
    exact view.writeView facts

/-- A pending call of `u` is one of `s`, with the same saved entry. -/
theorem pending_back (view : Pid1View s u) {tid : Tid}
    (call : KernelData.PendingSyscall u.external tid) :
    ∃ prior : KernelData.PendingSyscall s.external tid, prior.entry = call.entry := by
  obtain ⟨selected, found, phase⟩ := pendingSyscall_lookup call
  have was : s.external.task? tid = some call.task := (view.task tid) ▸ found
  have present : (s.external.task? tid).isSome = true := by rw [was]; rfl
  have same : KernelData.TaskAt.task (s := s.external) (tid := tid) ⟨present⟩ = call.task := by
    change (s.external.task? tid).get _ = call.task
    simp [was]
  let prior : KernelData.PendingSyscall s.external tid :=
    { present, selected := view.current ▸ selected,
      pending := by
        change (KernelData.TaskAt.task (s := s.external) (tid := tid) ⟨present⟩).phase.syscallEntry?.isSome = true
        rw [same, phase]
        rfl }
  refine ⟨prior, ?_⟩
  obtain ⟨_, lookup, saved⟩ := pendingSyscall_lookup prior
  have task : prior.task = call.task := Option.some.inj (lookup.symm.trans was)
  rw [task, phase] at saved
  exact (Task.Phase.syscall.inj saved).symm

theorem blockedSession (view : Pid1View s u) (old : Pid1BlockedSessionDescriptor s) :
    Pid1BlockedSessionDescriptor u := by
  intro task entry it found phase
  have prior : s.external.task? pid1 = some task := by
    rw [← view.task]
    exact found
  obtain ⟨id, table, fd, desc, tabled, descriptor, file⟩ := old prior phase
  refine ⟨id, table, fd, desc, ?_, descriptor, file⟩
  rw [view.table]
  exact tabled

theorem nsmIoctl (view : Pid1View s u) {n : DescriptorNumber} (old : Pid1NsmIoctl s n) :
    Pid1NsmIoctl u n := by
  refine ⟨?_, view.blockedSession old.2⟩
  intro call number arg
  obtain ⟨prior, entry⟩ := view.pending_back call
  obtain ⟨table, tabled, fd, named, target, flag⟩ :=
    old.1 prior (by rw [entry]; exact number) (by rw [entry]; exact arg)
  have next : u.external.currentFileTable? = some table := by
    have tasks : u.external.task? = s.external.task? := funext view.task
    have tables : u.external.fileTable? = s.external.fileTable? := funext view.table
    show (u.external.current.bind u.external.task?).bind
      (fun t => u.external.fileTable? t.fileTable) = some table
    rw [view.current, tasks, tables]
    exact tabled
  obtain ⟨after, opened, same⟩ := view.forth _ _ fd.openFilePresent
  have plain : ∀ state, fd.openFile.target ≠ .epoll state := by
    intro state bad
    rw [target] at bad
    cases bad
  rw [same.eq plain] at opened
  exact ⟨table, next, ⟨fd.descriptor, fd.entry, fd.openFile, fd.descriptorPresent, opened⟩,
    named, target, flag⟩

theorem selected (view : Pid1View s u) (now : Control.selected u) : Control.selected s := by
  obtain ⟨current, user⟩ := now
  exact ⟨view.current ▸ current, (view.task pid1) ▸ user⟩

theorem forkPipes (view : Pid1View s u) (old : ForkPipeStatuses s) : ForkPipeStatuses u := by
  intro now rip rax
  obtain ⟨input, output, inputPipe, outputPipe, held2, held5, target2, status2, target5, status5⟩ :=
    old (view.selected now) (view.rip ▸ rip) (view.rax ▸ rax)
  refine ⟨input, output, inputPipe, outputPipe, view.held_forth held2 ?_, view.held_forth held5 ?_,
    target2, status2, target5, status5⟩
  · intro state bad
    rw [target2] at bad
    cases bad
  · intro state bad
    rw [target5] at bad
    cases bad

end Pid1View

/-- The whole descriptor field across a step that leaves PID 1's view alone. -/
theorem Pid1Fds.of_view {s u : KernelState} (old : Pid1Fds s) (view : Pid1View s u) : Pid1Fds u :=
  ⟨view.slots old.1, view.outstanding old.2.1, fun n => view.nsmIoctl (old.2.2.1 n),
    view.forkPipes old.2.2.2⟩

/-- A network event changes sockets and the payload of epoll descriptions only. -/
theorem Pid1View.network {p s u id event es}
    (step : Engine.step p s (.network id event) = .next u es) : Pid1View s u := by
  have view := EngineProjection.network_view step
  have files : ∀ fd, (u.external.openFiles.openFiles.get? fd).map
        (fun x : OpenFile => match x.target.testEpoll with
          | .is _ => {x with target := .epoll {}}
          | .isNot | .unknown => x) =
      (s.external.openFiles.openFiles.get? fd).map
        (fun x : OpenFile => match x.target.testEpoll with
          | .is _ => {x with target := .epoll {}}
          | .isNot | .unknown => x) :=
    fun fd => congrArg (fun v : EngineProjection.EngineSocketView => v.file fd) view
  have framed : ∀ a b : OpenFile,
      (match a.target.testEpoll with
        | .is _ => {a with target := .epoll {}}
        | .isNot | .unknown => a) =
      (match b.target.testEpoll with
        | .is _ => {b with target := .epoll {}}
        | .isNot | .unknown => b) → SameOpenFile b a := by
    rintro ⟨ta, oa, fa⟩ ⟨tb, ob, fb⟩ eq
    cases ta <;> cases tb <;>
      first
      | exact .inr ⟨_, _, rfl, rfl⟩
      | exact .inl eq
      | (exfalso; exact OpenTarget.noConfusion (congrArg OpenFile.target eq))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.tasks) view
  · exact congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.current) view
  · exact congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.fileTables) view
  · intro fd after found
    have eq := files fd
    rw [found] at eq
    cases prior : s.external.openFiles.openFiles.get? fd with
    | none => rw [prior] at eq; cases eq
    | some before =>
      rw [prior] at eq
      exact ⟨before, rfl, framed after before (Option.some.inj eq)⟩
  · intro fd before found
    have eq := files fd
    rw [found] at eq
    cases next : u.external.openFiles.openFiles.get? fd with
    | none => rw [next] at eq; cases eq
    | some after =>
      rw [next] at eq
      exact ⟨after, rfl, framed after before (Option.some.inj eq)⟩
  · exact congrArg (fun v : EngineProjection.EngineSocketView => v.machine.RIP) view
  · exact congrArg (fun v : EngineProjection.EngineSocketView => v.machine.regValue .rax) view

end ProvableZdr.Gate.Proof
