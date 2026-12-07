import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers
import ProvableZdr.Gate.Proof.Machine.Pid1Frame

/-! # The halves of the `fds` field (`Pid1Fds`) and the frame of its slot table

`Pid1Fds` has two halves.

* The slot table (`Pid1FdsSlots`) reads PID 1's descriptor table backward: a slot is empty or
  holds a description of its kind. Any step that creates no descriptor in PID 1's table and keeps
  the kind of every surviving description keeps it (`Pid1SlotsBack`, `Pid1FdsSlots.of_back`).
  `ChildKept` and `ChildReplied` are such frames, so scheduling, a run decision and
  every handler on the closed census are proved here. What remains are the handlers
  outside that census and the resume decision, as named leaves.
* The call-site half (`Pid1CallFds`: the outstanding write, the NSM ioctl and the fork pipes)
  says a descriptor is *present* at a program position. A step that brings PID 1 to such a
  position needs the position's descriptor facts, and a step by another task needs the held
  description to survive. Both are named leaves per decision kind.

The step cases are in `Machine/Pid1Cases.lean`. This module does not import `SiteCase`. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls
open ProvableZdr.Gate.Contracts.Reply

/-! ## The backward frame of PID 1's slots -/

/-- `u` gives PID 1 no descriptor `k` did not: no table gains a descriptor, no description
appears, and PID 1 keeps its table. -/
structure Pid1SlotsBack (k u : KernelData) : Prop where
  tables : TablesKept k u
  files : FilesKept k u
  task : ∀ new, u.task? pid1 = some new →
    ∃ old, k.task? pid1 = some old ∧ new.fileTable = old.fileTable

namespace Pid1SlotsBack

theorem trans {a b c : KernelData} (ab : Pid1SlotsBack a b) (bc : Pid1SlotsBack b c) :
    Pid1SlotsBack a c := by
  refine ⟨ab.tables.trans bc.tables, ab.files.trans bc.files, ?_⟩
  intro new found
  obtain ⟨mid, was, late⟩ := bc.task new found
  obtain ⟨old, origin, early⟩ := ab.task mid was
  exact ⟨old, origin, late.trans early⟩

theorem of_replied {k u : KernelData} (replied : ChildReplied k u) : Pid1SlotsBack k u := by
  refine ⟨replied.tables, replied.files, ?_⟩
  intro new found
  obtain ⟨old, was, _, table, _⟩ := replied.tasks pid1 new found
  exact ⟨old, was, table⟩

theorem of_kept {k u : KernelData} (kept : ChildKept k u) : Pid1SlotsBack k u :=
  of_replied kept.replied

/-- The current task saves a syscall entry: no table or description changes. -/
theorem enter (k : KernelData) (tid : Tid) (caller : Task) (entry : SyscallEntry)
    (found : k.task? tid = some caller) :
    Pid1SlotsBack k (k.setTask tid {caller with phase := .syscall entry}) := by
  refine ⟨.of_eq rfl, .of_eq rfl, ?_⟩
  intro new present
  rw [task?_setTask] at present
  split at present
  · rename_i same
    subst same
    cases present
    exact ⟨caller, found, rfl⟩
  · exact ⟨new, present, rfl⟩

/-- A descriptor PID 1 holds in the successor is one it held, on a description of the same kind
and status. -/
theorem held {s u : KernelState} (back : Pid1SlotsBack s.external u.external)
    {n : DescriptorNumber} {after : OpenFile} (now : descriptorFile? u pid1 n = some after) :
    ∃ before, descriptorFile? s pid1 n = some before ∧ after.status = before.status ∧
      TargetKept before.target after.target := by
  simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at now
  obtain ⟨task, found, table, tabled, entry, slot, opened⟩ := now
  obtain ⟨old, was, same⟩ := back.task task found
  obtain ⟨prior, earlier, «slots»⟩ := back.tables _ table tabled
  obtain ⟨before, origin, status, target⟩ := back.files.opened _ after opened
  refine ⟨before, ?_, status, target⟩
  simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff]
  exact ⟨old, was, prior, same ▸ earlier, entry, «slots» n entry slot, origin⟩

end Pid1SlotsBack

/-- Descriptor lookup on a `KernelData` directly (agrees with `descriptorFile?`). -/
def kernelDescriptorFile? (k : KernelData) (tid : Tid) (n : DescriptorNumber) : Option OpenFile :=
  (k.task? tid).bind fun task =>
    (k.fileTable? task.fileTable).bind fun table =>
      (table.descriptors.get? n).bind fun entry =>
        k.openFiles.openFiles.get? entry.openFileId

theorem kernelDescriptorFile?_eq (s : KernelState) (tid : Tid) (n : DescriptorNumber) :
    kernelDescriptorFile? s.external tid n = descriptorFile? s tid n := by
  simp [kernelDescriptorFile?, descriptorFile?]

/-- PID 1's own descriptors in `u` come from PID 1's descriptors in `k`, on descriptions with the
same status and target kind.

Unlike `Pid1SlotsBack` (which demands global `TablesKept` and `FilesKept`), this PID-1-local
backward frame allows steps that touch only other tasks' tables or allocate fresh open descriptions
in them:
* PID 1's `fork` (57) allocates a new `FileTableId` for the child (breaking global `TablesKept`);
* a child's `dup2` (33) writes a descriptor into `child.fileTable` (breaking global `TablesKept`);
* the engine's `open` (2) allocates a fresh `OpenFileId` and inserts a descriptor into
  `child.fileTable` (breaking both global `TablesKept` and global `FilesKept`). -/
structure Pid1OwnSlotsBack (k u : KernelData) : Prop where
  held : ∀ {n : DescriptorNumber} {after : OpenFile},
    kernelDescriptorFile? u pid1 n = some after →
      ∃ before, kernelDescriptorFile? k pid1 n = some before ∧
        after.status = before.status ∧ TargetKept before.target after.target

namespace Pid1OwnSlotsBack

theorem refl (k : KernelData) : Pid1OwnSlotsBack k k :=
  ⟨fun now => ⟨_, now, rfl, .refl _⟩⟩

theorem trans {a b c : KernelData} (ab : Pid1OwnSlotsBack a b) (bc : Pid1OwnSlotsBack b c) :
    Pid1OwnSlotsBack a c := by
  refine ⟨fun now => ?_⟩
  obtain ⟨mid, was, s2, t2⟩ := bc.held now
  obtain ⟨before, origin, s1, t1⟩ := ab.held was
  exact ⟨before, origin, s2.trans s1, t1.trans t2⟩

theorem of_back {k u : KernelData} (back : Pid1SlotsBack k u) : Pid1OwnSlotsBack k u := by
  refine ⟨fun {n after} now => ?_⟩
  simp only [kernelDescriptorFile?, Option.bind_eq_some_iff] at now ⊢
  obtain ⟨task, found, table, tabled, entry, slot, opened⟩ := now
  obtain ⟨old, was, same⟩ := back.task task found
  obtain ⟨prior, earlier, «slots»⟩ := back.tables _ table tabled
  obtain ⟨before, origin, status, target⟩ := back.files.opened _ after opened
  exact ⟨before, ⟨old, was, prior, same ▸ earlier, entry, «slots» n entry slot, origin⟩, status, target⟩

theorem of_replied {k u : KernelData} (replied : ChildReplied k u) : Pid1OwnSlotsBack k u :=
  of_back (.of_replied replied)

theorem of_kept {k u : KernelData} (kept : ChildKept k u) : Pid1OwnSlotsBack k u :=
  of_back (.of_kept kept)

theorem of_departs {k u : KernelData} (departs : Departs k u) : Pid1OwnSlotsBack k u :=
  of_back ⟨departs.tables, departs.files, fun new got => by
    obtain ⟨old, was, _, table, _⟩ := departs.tasks pid1 new got
    exact ⟨old, was, table⟩⟩

end Pid1OwnSlotsBack

theorem Pid1OptionalDescriptor.of_ownBack {s u : KernelState} {n : DescriptorNumber}
    {kind : OpenTarget → Prop} (old : Pid1OptionalDescriptor s n kind)
    (plain : ∀ target, kind target → PlainTarget target)
    (back : Pid1OwnSlotsBack s.external u.external) : Pid1OptionalDescriptor u n kind := by
  cases now : descriptorFile? u pid1 n with
  | none => exact .inl (by rw [now]; rfl)
  | some after =>
    obtain ⟨before, held, _, target⟩ := back.held ((kernelDescriptorFile?_eq u pid1 n).trans now)
    rw [kernelDescriptorFile?_eq s pid1 n] at held
    rcases old with empty | ⟨file, found, good⟩
    · rw [held] at empty
      cases empty
    · obtain rfl : file = before := Option.some.inj (found.symm.trans held)
      exact .inr ⟨after, now, by rw [target.eq (plain _ good)]; exact good⟩

/-- The slot table across a step whose PID-1 descriptors all come from `s`. -/
theorem Pid1FdsSlots.of_ownBack {s u : KernelState} (old : Pid1FdsSlots s)
    (back : Pid1OwnSlotsBack s.external u.external) : Pid1FdsSlots u := by
  obtain ⟨nsm, sock, model, p3, p4, p5, p6, p7, above⟩ := old
  have pipe : ∀ target : OpenTarget, (∃ id, target = .pipe id) → PlainTarget target := by
    rintro _ ⟨_, rfl⟩
    exact ⟨nofun, nofun, nofun⟩
  refine ⟨nsm.of_ownBack ?_ back, sock.of_ownBack ?_ back, model.of_ownBack ?_ back,
    p3.of_ownBack pipe back, p4.of_ownBack pipe back, p5.of_ownBack pipe back,
    p6.of_ownBack pipe back, p7.of_ownBack pipe back, ?_⟩
  · rintro _ (rfl | rfl) <;> exact ⟨nofun, nofun, nofun⟩
  · rintro _ ⟨_, rfl⟩
    exact ⟨nofun, nofun, nofun⟩
  · rintro _ (rfl | ⟨_, rfl⟩) <;> exact ⟨nofun, nofun, nofun⟩
  · intro n large
    cases now : descriptorFile? u pid1 n with
    | none => rfl
    | some after =>
      obtain ⟨before, held, _⟩ := back.held ((kernelDescriptorFile?_eq u pid1 n).trans now)
      rw [kernelDescriptorFile?_eq s pid1 n, above n large] at held
      cases held

/-- The slot table across a step that gives PID 1 no new descriptor. -/
theorem Pid1FdsSlots.of_back {s u : KernelState} (old : Pid1FdsSlots s)
    (back : Pid1SlotsBack s.external u.external) : Pid1FdsSlots u :=
  old.of_ownBack (.of_back back)

/-- The call-site half of `Pid1Fds`. -/
def Pid1CallFds (s : KernelState) : Prop :=
  Pid1OutstandingWrite s ∧ (∀ number, Pid1NsmIoctl s number) ∧ ForkPipeStatuses s

theorem Pid1Fds.of_halves {s : KernelState} («slots» : Pid1FdsSlots s) (calls : Pid1CallFds s) :
    Pid1Fds s :=
  ⟨«slots», calls.1, calls.2.1, calls.2.2⟩

/-- PID 1's table has no descriptor or reservation at `n`. -/
def Pid1SlotFree (s : KernelState) (n : DescriptorNumber) : Prop :=
  ∀ task table, s.external.task? pid1 = some task →
    s.external.fileTable? task.fileTable = some table → table.occupied n = false

/-- PID 1 holds an open description at `n`. -/
def Pid1SlotHeld (s : KernelState) (n : DescriptorNumber) : Prop :=
  (descriptorFile? s pid1 n).isSome = true

/-- The slots PID 1's table has free when it issues an allocating call with saved entry `entry`:

* `socket` (41): slot 0 is held and slot 1 is free, so the socket lands in slot 1;
* `pipe2` (293): slots 0 and 1 are held and two of slots 2 to 7 are free, so both ends land there;
* `open` (2): the marker and the NSM device are opened with slot 0 free, and the model file `/m`
  is opened either with slots 0 and 1 held and slot 2 free, or on the early cleanup failure path
  with `O_WRONLY | O_TRUNC | O_CLOEXEC` (`0x80201`, no `O_CREAT`) while inode 7 is absent so the
  `open` fails with `-ENOENT` and installs no descriptor.

Counterexample requiring the failure-path disjunct in `atOpen` (and `pid1ModelOpenSite`): during
boot, after `open("/.zdr-eif")`, `read`, `close(0)`, `mmap`, and `open("/dev/nsm")` leave slot 0
held and slot 1 free, `boot::connect(9000)` (`0x400aa7` → `0x400518: socket(41)`) can receive
`-ENOMEM` via `Socket.Create.socket`'s `readFileAllocError?` answer (even with `CAP_SYS_ADMIN`).
`boot::connect` returns `1`, `gate_main` exits (`0x400aac → 0x4009a6 → 0x40000f`) into `gate_stop`
(`0x400083`) and `gate_cleanup` (`0x4005f0`); with `CHILD = 0` and `ACTIVE = 0`, `0x40060e` jumps
to `0x4008c9` and calls `open_once<0x80201, 0>("/m")` (`0x4003e6`) with slot 1 free (or slots 0
and 1 both free if an earlier boot `open` returned `-ENOMEM`) and `metadata.get? 7 = none`.

`Coverage.Pid1CallSites` and `Coverage.Pid1Ctx` give the call's wrapper and its constant
registers. They do not give this: which slots are free is the order of the gate's earlier `open`,
`socket`, `pipe2` and `close` calls. -/
structure Pid1InstallSite (s : KernelState) (entry : SyscallEntry) : Prop where
  atSocket : Engine.syscallNumber entry.context = 41 → Pid1SlotHeld s 0 ∧ Pid1SlotFree s 1
  atPipe2 : Engine.syscallNumber entry.context = 293 → Pid1SlotHeld s 0 ∧ Pid1SlotHeld s 1 ∧
    ∃ a b : Nat, 2 ≤ a ∧ a < b ∧ b ≤ 7 ∧ Pid1SlotFree s a ∧ Pid1SlotFree s b
  atOpen : Engine.syscallNumber entry.context = 2 →
    (Pid1SlotFree s 0 ∧
      (memory s pid1 (Engine.syscallArguments entry.context).arg1.toNat 10 =
          some ("/.zdr-eif".toUTF8.push 0) ∨
        memory s pid1 (Engine.syscallArguments entry.context).arg1.toNat 9 =
          some ("/dev/nsm".toUTF8.push 0))) ∨
    (((Pid1SlotHeld s 0 ∧ Pid1SlotHeld s 1 ∧ Pid1SlotFree s 2) ∨
        ((Engine.syscallArguments entry.context).arg2.toNat = 0x80201 ∧
          s.external.fileSystem.metadata.get? 7 = none)) ∧
      memory s pid1 (Engine.syscallArguments entry.context).arg1.toNat 3 =
        some ("/m".toUTF8.push 0))

end ProvableZdr.Gate.Proof
