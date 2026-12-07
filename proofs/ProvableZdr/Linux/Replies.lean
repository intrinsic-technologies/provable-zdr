import LinuxUserPrelude
import LinuxUserProofs.Lift.Eval
import LinuxUserProofs.Memory
import LinuxUserProofs.VM.CallSteps
import LinuxUserProofs.VM.LoadChunks
import LinuxUserProofs.VM.Read
import LinuxUserProofs.VM.UserMemory
import LinuxUserProofs.VM.WriteEvery
import ProvableZdr.Spec.Basic
import X86Proofs.Lift.Generated.Values
import X86Proofs.VM.Frame

/-!
# Replies to calls: address-space facts, the tty `read`, the completed syscall

- Address-space facts: a prefix read whose every byte reads is whole (`readPrefix_length_full`); bytes
  the program may write are bytes the kernel's write-prefix reads (`readByte?_write_of_accessible`); a
  range of pages that show no file shows none (`showsFileIn_of_noFile`); a write the space accepts in
  full, to such pages, goes on (`writeBytes_isSome`).
- `read_tty_execute`: a tty `read`, on every answer list and CPU.
- `engine_reply_complete`, `completedSyscall_of`: the kernel engine's reply to a pending call
  (`Engine.step` on `.reply`), and the Ladder's record of it (`Ladder.completedSyscall`), for any call.
-/

namespace ProvableZdr.Linux

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-! ## Address-space facts -/

/-- A prefix read whose every byte the space reads, at user addresses, reads them all. -/
theorem readPrefix_length_full (space : AddressSpace) (backing : BackingStore)
    (acc : AddressSpace.Access) : ∀ (n addr : Nat), addr + n ≤ AddressSpace.userAddressLimit →
    (∀ i < n, (space.readByte? backing acc (addr + i)).isSome = true) →
    (space.readPrefix backing acc addr n).bytes.length = n
  | 0, _, _, _ => rfl
  | n + 1, addr, hb, h => by
    have user : AddressSpace.isUserAddress addr = true := by
      simp only [AddressSpace.isUserAddress, decide_eq_true_eq]; omega
    obtain ⟨b, hb0⟩ := Option.isSome_iff_exists.mp (by simpa using h 0 (by omega))
    have ih := readPrefix_length_full space backing acc n (addr + 1) (by omega)
      (fun i hi => by simpa [Nat.add_assoc, Nat.add_comm 1 i] using h (i + 1) (by omega))
    simp only [AddressSpace.readPrefix, user, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hb0,
      List.length_cons, ih]

/-- Bytes writable by the program are bytes the kernel's write-prefix reads. -/
theorem readByte?_write_of_accessible {m : KernelData} {space : AddressSpace} {a : BitVec 64}
    {n : Nat} (hspace : m.currentSpace? = some space) (h : Accessible .Memory_Write m a n) :
    ∀ i < n, (space.readByte? m.backing .write (a.toNat + i)).isSome = true := by
  intro i hi
  obtain ⟨mapping, mapped, permitted⟩ := h i hi
  have current : Memory.space m = space := by simp [Memory.space, hspace]
  rw [current] at mapped
  obtain ⟨page, backed⟩ := Memory.backed_of_page_permissions permitted
  have allows : mapping.permissions.allows .write = true := by
    rcases mapping with ⟨backing, ⟨r, w, e⟩, kind, grows, state⟩
    cases kind <;> cases state <;> cases r <;> cases w <;> cases e <;>
      simp_all [AddressSpace.Mapping.pagePermissions, Machine.Platform.access,
        AddressSpace.Permissions.allows]
  simp [AddressSpace.readByte?, AddressSpace.resolve, mapped, backed, allows]

/-- No page of the range shows a file: the write needs no copy first. -/
theorem showsFileIn_go_false (space : AddressSpace) : ∀ (pages page : Nat),
    (∀ p, page ≤ p → p < page + pages → ∀ m, space.mapping? p = some m → m.showsFile = false) →
    AddressSpace.showsFileIn.go space page pages = false
  | 0, _, _ => rfl
  | pages + 1, page, h => by
    have ih := showsFileIn_go_false space pages (page + 1)
      (fun p h1 h2 m hm => h p (by omega) (by omega) m hm)
    have hp : (space.mapping? page).any (·.showsFile) = false := by
      cases hm : space.mapping? page with
      | none => rfl
      | some m => simpa using h page (Nat.le_refl _) (by omega) m hm
    simp only [AddressSpace.showsFileIn.go, hp, ih, Bool.or_false]

theorem showsFileIn_of_noFile {space : AddressSpace} {a len : Nat} (h : NoFilePages space a len) :
    space.showsFileIn a len = false := by
  unfold AddressSpace.showsFileIn
  by_cases hl : len = 0
  · simp [hl]
  · have hmono := Nat.div_le_div_right (c := BackingStore.pageSize)
      (show a ≤ a + len - 1 by omega)
    rw [showsFileIn_go_false space _ _ (fun p h1 h2 m hm => h p h1 (by
      simp only [BackingStore.pagesSpanned] at h2; omega) m hm)]
    simp

/-- A write the space accepts in full, to pages that show no file, goes on. -/
theorem writeBytes_isSome {space : AddressSpace} {backing : BackingStore} {a : Nat}
    {bytes : List UInt8}
    (hacc : space.accessiblePrefix backing .write a bytes.length = bytes.length)
    (hshow : space.showsFileIn a bytes.length = false) :
    ∃ b, space.writeBytes backing a bytes = some b := by
  simp [AddressSpace.writeBytes, hacc, hshow, guard]

/-! ## The calls, for every answer list and CPU -/

/-- **A tty `read`, on every answer list and CPU.** For a readable descriptor on a tty with a line,
a nonempty request in user space that reaches no gap, its buffer in no file page, its bytes taken
from the input (`hinput`) and written (`hw`): with no answers the call returns their count, the
buffer written and the tty's input past them; any answer is refused. -/
theorem read_tty_execute (k : KernelData) (args : RawArguments) (answers : List Answer)
    (cpu : CpuInfo) {table : FileTable} {entry : DescriptorEntry} {file : OpenFile}
    {space : AddressSpace} {tty : TtyId} {terminal terminal' : Tty} {line bytes : List UInt8}
    {b : BackingStore}
    (tableFound : k.currentFileTable? = some table)
    (entryFound : table.descriptors.get? (args.arg1.setWidth 32).toNat = some entry)
    (openFound : k.openFiles.openFiles.get? entry.openFileId = some file)
    (isTty : file.target = .tty tty) (readable : file.readable?.isSome = true)
    (ttyFound : k.tty? tty = some terminal) (master : terminal.isPtyMaster = false)
    (canonical : terminal.canonical = true) (spaceFound : k.currentSpace? = some space)
    (userRange : AddressSpace.isUserRange args.arg2.toNat args.arg3.toNat = true)
    (hcount : args.arg3.toNat ≠ 0) (hcur : terminal.availableInput? = some line)
    (access : AccessOk k .write args.arg2.toNat
      (transferBound args.arg3.toNat line.length args.arg3.toNat))
    (nofile : NoFilePages space args.arg2.toNat args.arg3.toNat)
    (referenced : k.allKvmReferenced = true)
    (hinput : terminal.readInput args.arg3.toNat
      (readDequeued args.arg3.toNat line.length (readBound k space args line)) =
        some (bytes, terminal'))
    (hw : space.writeBytes k.backing args.arg2.toNat (bytes.take (readBound k space args line)) =
      some b) :
    Syscalls.execute k Read.number args answers cpu =
      if answers = [] then .ok ⟨.returns (readResult bytes (readBound k space args line)),
        ({ k with backing := b } : KernelData).modifyTty tty (fun _ => terminal'), []⟩
      else .error (.input .extra) := by
  obtain ⟨c, ttyEq, termEq, bufferEq, requestEq, lineEq, boundEq, run⟩ :=
    read_execute_run_tty (growths := some []) (cpu := cpu) k args answers table entry file
      space tty terminal line tableFound entryFound openFound isTty readable ttyFound
      master canonical spaceFound userRange hcount hcur access
  have hinput' : c.tty.readInput c.request (readDequeued c.request c.line.length c.bound) =
      some (bytes, terminal') := by
    rw [termEq, requestEq, lineEq, boundEq]; exact hinput
  rw [readTtyEffect_run k c answers _ terminal' hinput', bufferEq, ttyEq, boundEq] at run
  have present : k.currentTask?.isSome = true := by
    cases hfound : k.currentTask? with
    | none => simp [KernelData.currentSpace?, hfound] at spaceFound
    | some _ => rfl
  obtain ⟨task, htask⟩ := Option.isSome_iff_exists.mp present
  have hspaceT : k.space? task.space = some space := by
    simpa [KernelData.currentSpace?, htask] using spaceFound
  have hbound : readBound k space args line ≤ args.arg3.toNat := by
    simp only [readBound, transferBound]; omega
  have hlen : (bytes.take (readBound k space args line)).length ≤ args.arg3.toNat := by
    rw [List.length_take]; omega
  have hcopy := copyToUser_of_noFile (s := k) htask hspaceT
    (nofile.sub (a := args.arg2.toNat) (l := (bytes.take (readBound k space args line)).length)
      (Nat.le_refl _) (by omega))
  rw [hcopy, hw] at run
  exact runOutcome_release_rest k _ answers answers _ _
    (growingStacks_run_ok _ ⟨k, answers, [], none, cpu⟩ _ _ run) (by rw [← referenced]; rfl)
    (by change k.currentTask?.isSome = true; exact present)

/-! ## The engine's reply and the syscall it completes -/

/-! ## The engine's reply and the syscall it completes -/

/-- The engine's reply to a pending call of a task without seccomp filters, whose call (on the
profile's CPU information) gives `result`: `completeSyscall` of it. -/
theorem engine_reply_complete (s : KernelState) (t : Tid) (task : Task) (e : SyscallEntry)
    (answers : List Syscalls.Answer) (result : Syscalls.Result)
    (hcurrent : s.external.current = some t) (htask : s.external.task? t = some task)
    (hphase : task.phase = .syscall e) (hfilters : task.seccompFilters = [])
    (hexec : Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff)
      (Engine.syscallArguments e.context) answers profileCpu = .ok result) :
    Engine.step Machine.Profile.platform s (.reply answers) =
      Engine.completeSyscall Machine.Profile.platform s t result := by
  obtain ⟨call, hcall, hcalltask, hcallentry⟩ := pendingSyscall?_of hcurrent htask hphase
  simp only [Engine.step, hcurrent, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, hcall]
  unfold Engine.replySyscall Engine.seccompVerdict
  simp only [hcalltask, hfilters, hcallentry, syscallNumber_eq, hexec]

/-- The bytes `Ladder.completedSyscall` records a call of number `number` as passing: a `write`'s
buffer or a `poll`'s array, read before it ran; none for another call. -/
def passedOf (k : KernelData) (task : Task) (number : Nat) (arguments : RawArguments) :
    List UInt8 :=
  if number = Write.number.toNat ∨ number = Poll.number.toNat then
    ((k.space? task.space).map fun space =>
      (space.readPrefix k.backing .read
        (if number = Poll.number.toNat then arguments.arg1.toNat else arguments.arg2.toNat)
        (if number = Poll.number.toNat then 8 * arguments.arg2.toNat
          else arguments.arg3.toNat)).bytes).getD []
  else []

/-- **The syscall a reply completes** (`Ladder.completedSyscall`). For the current task `t`, without
seccomp filters, in a pending call with entry `e`, whose call (on `completedSyscall`'s CPU
information, the default) gives `result`, which the engine's `completeSyscall` goes on with: the
call's number and arguments, the bytes it passed, and the result its outcome gives (`hres`). -/
theorem completedSyscall_of (s : KernelState) (t : Tid) (task : Task) (e : SyscallEntry)
    (answers : List Syscalls.Answer) (result : Syscalls.Result) (res : Option Int)
    (hcurrent : s.external.current = some t) (htask : s.external.task? t = some task)
    (hphase : task.phase = .syscall e) (hfilters : task.seccompFilters = [])
    (hexec : Syscalls.execute s.external
      (BitVec.ofNat 64 (e.context.get .rax &&& 0xffffffff).toNat)
      (Engine.syscallArguments e.context) answers = .ok result)
    {s' : KernelState} {ev : List Event}
    (hnext : Engine.completeSyscall Machine.Profile.platform s t result = .next s' ev)
    (hres : (∃ value, result.outcome = .returns value ∧ res = some value.toInt) ∨
      (result.outcome = .exits ∧ res = none)) :
    ProvableZdr.Ladder.completedSyscall ProvableZdr.Spec.P s answers =
      some {
        tid := t
        number := (e.context.get .rax &&& 0xffffffff).toNat
        arguments := Engine.syscallArguments e.context
        passedBytes := passedOf s.external task (e.context.get .rax &&& 0xffffffff).toNat
          (Engine.syscallArguments e.context)
        result := res } := by
  rcases hres with ⟨value, hout, rfl⟩ | ⟨hout, rfl⟩ <;>
  simp only [ProvableZdr.Ladder.completedSyscall, hcurrent, Option.bind_eq_bind, Option.bind_some, htask,
    hphase, hfilters, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hexec,
    ProvableZdr.Spec.P, hnext, hout, Option.pure_def] <;> rfl

end ProvableZdr.Linux
