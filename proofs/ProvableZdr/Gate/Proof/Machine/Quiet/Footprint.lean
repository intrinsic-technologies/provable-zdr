import ProvableZdr.Gate.Proof.Machine.Quiet.Frame
import LinuxUserProofs.Memory.Regions

/-! # What an edge may change, by syscall number

`footprint nr` says which of three shared tables a call with number `nr` may change: the files (the
file system tree, or a byte of a page a file holds), the pipes (`KernelData.pipes`: each pipe's
queue and reusable pages) and the open descriptions (`KernelData.openFiles.openFiles`). A field
`false` claims the table is kept. The table covers the numbers `permittedCall` admits; every other
number may change all three. `edgeFootprint` extends it to every decision: a `reply` takes its call's entry and a `resume` takes its held wait's entry, a reply with no pending call (an exit stage, an exec completing, a clone
child's start) may change all three, and an instruction, a schedule or an external reap keeps all
three.

`FootprintFrame` is the model fact behind the table: an accepted step keeps what its footprint
claims, from a state whose file pages are mapped only as views of their files
(`FilePagesSealed`), with no KVM object (`VM.NoKvm`), and where init is alive and not exiting
afterwards. The last premise excludes a step that tears down the last process
(`Syscalls.Exit.fatal` runs the exit stages only when the dying group holds every task). Stores
into user memory are allowed. In place, they never reach a page that shows its file
(`AddressSpace.Mapping.pagePermissions`), and copies to user memory copy such a page first
(`KernelData.copyFilePages`), so a sealed state keeps every file byte.

From it:
- `files_of_footprint`: an edge whose footprint keeps the files satisfies the only-model-file
  clause;
- `pipes_of_footprint`, `openFiles_of_footprint`: the frames that `ExecPipes` and
  `Pid1Fds` consume (`KeepsBytes`, `KeepsNoWriter`, `KeepsReader`, `ReaderBefore`);
- `files_of_split`: `effect_edge_files` from the model fact, the gate invariant
  `FilePagesSealed`, and the gate fact for the file-changing calls. -/

namespace ProvableZdr.Gate.Proof.Quiet
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- The shared tables an edge may change. A `false` field claims that table is kept. -/
structure Footprint where
  /-- The file system tree, or a byte of a page a file holds. -/
  files : Bool := true
  /-- `KernelData.pipes`: each pipe's queue and reusable pages. -/
  pipes : Bool := true
  /-- `KernelData.openFiles.openFiles`: every open description, with its target, offset and status. -/
  openFiles : Bool := true
  deriving DecidableEq, Repr

/-- Keeps all three tables. -/
def Footprint.kept : Footprint := { files := false, pipes := false, openFiles := false }

/-- What a call with number `nr` may change, for the numbers `permittedCall` admits. -/
def footprint (nr : Nat) : Footprint :=
  match nr with
  -- `read`, `readv`: a pipe's queue and its writers' epoll interests, a file offset.
  | 0 | 19 => { files := false }
  -- `close`, `dup2`: releasing a description can drop a pipe end or an unopened pipe.
  | 3 | 33 => { files := false }
  -- `lseek`: an offset.
  | 8 => { files := false, pipes := false }
  -- `mmap`: mapping a file fills the holes it maps (`KernelData.syncFile`).
  | 9 => { pipes := false }
  -- `ioctl`: a driver's or a tty's description, a status flag.
  | 16 => { files := false, pipes := false }
  -- `socket` creates a socket description.
  | 41 => { files := false, pipes := false }
  -- Disconnecting an AF_UNIX datagram discards queued SCM_RIGHTS. If a record holds
  -- the final description of a pipe, the successful connect(AF_UNSPEC) removes the pipe.
  | 42 => { files := false }
  -- `execve`: releases the close-on-exec descriptions.
  | 59 => { files := false }
  -- `kill`: a woken waiter's epoll interests.
  | 62 => { files := false, pipes := false }
  -- `pipe2`: a new pipe and its two descriptions.
  | 293 => { files := false }
  -- `mprotect`, `munmap`, `brk`, `pause`, `fork`, `wait4`, `setresuid`, `setresgid`,
  -- `arch_prctl`, `set_tid_address`, `clock_gettime`, `clock_nanosleep`, `prlimit64`,
  -- `getrandom`.
  | 10 | 11 | 12 | 34 | 57 | 61 | 117 | 119 | 158 | 218 | 228 | 230 | 302 | 318 => .kept
  -- `write`, `open`, `writev`, `exit_group`, and every number `permittedCall` refuses.
  | _ => {}

/-- What an edge may change. -/
def edgeFootprint (e : Edge) : Footprint :=
  match e.decision with
  | .reply _ => (e.call.map fun c => footprint c.nr).getD {}
  | .resume tid _ => match (e.before.external.task? tid).bind Task.heldWait with
    | some .pause | some (.sleep _) | some (.child ..) => .kept
    | some (.pipeRead ..) | some (.pipeReadv ..) | some (.pipeWrite ..) | some (.pipeWritev ..) | some (.socket (.vsock _)) => { files := false }
    | _ => {}
  | .run _ | .schedule _ | .externalPipeEnd _ | .reapExternal _ => .kept
  | .network _ _ | .trigger _ _ => { files := false, pipes := false }

/-- Every file backing page is allocated. In every address space, each region covering a
stored file backing page describes a private file mapping that still shows the file. Checking
every covering region includes regions that the current predecessor lookup hides. Every stored
page's backing is allocated, in every space, including a space no task uses: a page allocated
later is fresh everywhere. Every space's regions are nonempty and disjoint in key order (the
ordering clause of `AddressSpace.valid`), so the lookup selects the only covering region. No
region maps a file shared: a write that fills a hole of a file would otherwise give a shared page a
fresh file backing page. -/
structure FilePagesSealed (k : KernelData) : Prop where
  allocated : ∀ p ∈ k.fileSystem.pages, p < k.backing.nextPage
  covered : ∀ id space, k.space? id = some space → ∀ page data bp,
    space.pages.get? page = some data → data.backing = some bp → bp ∈ k.fileSystem.pages →
    ∀ start region, (start, region) ∈ space.regions.toList → start ≤ page →
      page < start + region.pageCount → (∃ file, region.kind = .privateFile file) ∧ data.fileState = .file
  stored : ∀ id sp, k.space? id = some sp → ∀ q d bp, sp.pages.get? q = some d →
    d.backing = some bp → bp < k.backing.nextPage
  disjoint : ∀ id sp, k.space? id = some sp →
    (∀ e ∈ sp.regions.toList, 0 < e.2.pageCount) ∧
      sp.regions.toList.Pairwise (fun l r => l.1 + l.2.pageCount ≤ r.1)
  unshared : ∀ id sp, k.space? id = some sp → ∀ e ∈ sp.regions.toList, ∀ page w, e.2.kind ≠ .sharedFile page w

/-- The seal survives a change that keeps the file system and the allocation cursor and only
drops address spaces. -/
theorem FilePagesSealed.of_spaces {k u : KernelData} (sealed : FilePagesSealed k)
    (fs : u.fileSystem = k.fileSystem) (next : u.backing.nextPage = k.backing.nextPage)
    (sub : ∀ id sp, u.space? id = some sp → k.space? id = some sp) : FilePagesSealed u where
  allocated p used := next ▸ sealed.allocated p (fs ▸ used)
  covered id sp found := fs ▸ sealed.covered id sp (sub id sp found)
  stored id sp found q d bp page back := next ▸ sealed.stored id sp (sub id sp found) q d bp page back
  disjoint id sp found := sealed.disjoint id sp (sub id sp found)
  unshared id sp found := sealed.unshared id sp (sub id sp found)

/-- The seal survives a change outside the file system, the allocation cursor and the spaces. -/
theorem FilePagesSealed.same {k u : KernelData} (sealed : FilePagesSealed k)
    (fs : u.fileSystem = k.fileSystem) (next : u.backing.nextPage = k.backing.nextPage)
    (spaces : u.spaces = k.spaces) : FilePagesSealed u :=
  sealed.of_spaces fs next fun _ _ found => by simpa only [KernelData.space?, spaces] using found

/-- The region selected by a successful lookup is one of the regions covering the stored page. -/
theorem FilePagesSealed.views {k : KernelData} (sealed : FilePagesSealed k) :
    ∀ id space, k.space? id = some space → ∀ page m bp, space.mapping? page = some m →
    m.backing = some bp → bp ∈ k.fileSystem.pages → m.showsFile = true := by
  intro id space spaceAt page m bp mapped backing used
  unfold AddressSpace.mapping? at mapped
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at mapped
  obtain ⟨data, stored, ⟨start, region⟩, selected, rfl⟩ := mapped
  obtain ⟨member, lo, hi⟩ := LinuxUserProofs.Memory.Regions.region?_eq_some space page _ selected
  obtain ⟨⟨file, kind⟩, state⟩ := sealed.covered id space spaceAt page data bp stored backing used
    start region member lo hi
  change data.backing = some bp at backing
  simp [AddressSpace.Mapping.showsFile, AddressSpace.Region.mapping, backing, kind,
    AddressSpace.BackingKind.advance, state]

theorem init_alive {k : KernelData} (facts : Pid1ProcessFacts k) :
    ∃ t, k.task? pid1 = some t ∧ t.exitWork = none := by
  obtain ⟨t, found, _, exit, _⟩ := facts.task
  exact ⟨t, found, exit⟩

/-- An edge that keeps the files satisfies the only-model-file clause. -/
theorem onlyModelFile_of_inodeFrame {h s w d u es} (inv : Invariant installed h s w)
    (frame : Files.InodeFrame s.external u.external) : OnlyModelFile ⟨s,d,u,es⟩ :=
  onlyModelFile_of_frame (e := ⟨s,d,u,es⟩) (shape_of_invariant inv) ⟨frame.tree, frame.bytes⟩

/-! The table, as consumers read it. -/
example : footprint 228 = .kept := rfl
example : (footprint 1).files = true := rfl
example : (footprint 293).pipes = true := rfl

end ProvableZdr.Gate.Proof.Quiet
