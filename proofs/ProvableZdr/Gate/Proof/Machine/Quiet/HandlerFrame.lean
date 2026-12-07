import ProvableZdr.Gate.Proof.Machine.Quiet.Tty
import ProvableZdr.Gate.Proof.Machine.Quiet.Footprint
import ProvableZdr.Gate.Proof.Machine.ChildWalk

/-! # Frame of a successful raw syscall handler

The catalog supplies the handler, including its stack-growth retries. The engine adds the
driver sweep, checks the outcome, and may deliver signals on the way back to the caller.
Both observations refer to the descriptor and tables at the start of the handler.

`CatalogHandlerFrames` asks for the frame of the 30 census handlers only. A consumer of the tty
half supplies the census membership of its call (`CensusCall`, from `permittedCall`); the tables
half needs none, because a number outside the census has the empty footprint
(`footprint_outside`). -/

namespace ProvableZdr.Gate.Proof.Quiet
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- The descriptor seen by write and writev at syscall entry. -/
def rawFile? (k : KernelData) (args : RawArguments) : Option OpenFile := do
  let table ← k.currentFileTable?
  let fd ← table.descriptors.get? (args.arg1.setWidth 32).toNat
  k.openFiles.openFiles.get? fd.openFileId

theorem rawFile_eq {s : KernelState} {tid} (current : s.external.current = some tid)
    (args : RawArguments) :
    rawFile? s.external args = descriptorFile? s tid (args.arg1.setWidth 32).toNat := by
  cases task : s.external.task? tid <;>
    simp [rawFile?, KernelData.currentFileTable?, KernelData.currentTask?, current, descriptorFile?, task]

def RawNoTtyWrite (nr : Nat) (args : RawArguments) (k : KernelData) : Prop :=
  (nr = 1 ∨ nr = 20) → ∀ f, rawFile? k args = some f → ∀ tty, f.target ≠ .tty tty

/-- The projections requested by a footprint row, with the source facts that its continuation
uses. Signal-frame stores need sealed pages when the row protects files. On a returning call,
the driver sweep is the identity for a kernel with no KVM object. -/
structure HandlerTables (row : Footprint) (k u : KernelData) : Prop where
  files : row.files = false → Files.InodeFrame k u ∧ FilePagesSealed u
  pipes : row.pipes = false → u.pipes = k.pipes
  openFiles : row.openFiles = false → u.openFiles.openFiles = k.openFiles.openFiles
  noKvm : row ≠ {} → VM.NoKvm u

/-- The postcondition shared by the two model facts. The tty projection is independent of
sealed pages, KVM objects and the survival of init. -/
structure HandlerEffect (nr : Nat) (args : RawArguments) (k u : KernelData) : Prop where
  tty : RawNoTtyWrite nr args k → TtyKept k u
  tables : FilePagesSealed k → VM.NoKvm k → (∃ t, u.task? pid1 = some t ∧ t.exitWork = none) →
    HandlerTables (footprint nr) k u

/-- A catalog entry's obligation on every successful run of its body. -/
def HandlerFrame (nr : Nat) (handler : Handler) : Prop :=
  ∀ (raw : RawArguments) {ctx last : Context} {out},
    (handler raw).run ctx = .ok (out, last) → HandlerEffect nr raw ctx.kernel last.kernel

/-- The interface used by the engine-side lookup: the handler frame of each call in the reply
census (`gateReplyNumbers`, the 30 numbers `permittedCall` admits). LinuxUser's other catalog
entries are not part of it: no permitted edge runs them. -/
def CatalogHandlerFrames : Prop :=
  ∀ number handler, number.toNat ∈ gateReplyNumbers → catalog.lookup number = some handler →
    HandlerFrame number.toNat handler

/-- A number outside the reply census has the empty footprint, which claims nothing. -/
theorem footprint_outside {n : Nat} (outside : n ∉ gateReplyNumbers) : footprint n = {} := by
  unfold footprint
  split <;> first | rfl | exact absurd (by decide) outside

/-- A footprint that claims something belongs to a census number. -/
theorem census_of_footprint {n : Nat} (row : footprint n ≠ {}) : n ∈ gateReplyNumbers :=
  Decidable.byContradiction fun outside => row (footprint_outside outside)

/-- The empty footprint's tables hold of any two kernels. -/
theorem HandlerTables.empty (k u : KernelData) : HandlerTables {} k u :=
  ⟨by simp, by simp, by simp, by simp⟩

/-- A change outside the observed tables, backing, spaces and KVM state. -/
theorem HandlerEffect.of_fields {nr raw} {k u : KernelData}
    (ttys : u.ttys = k.ttys := by rfl) (fs : u.fileSystem = k.fileSystem := by rfl)
    (back : u.backing = k.backing := by rfl) (spaces : u.spaces = k.spaces := by rfl)
    (pipes : u.pipes = k.pipes := by rfl)
    (descs : u.openFiles.openFiles = k.openFiles.openFiles := by rfl)
    (vms : u.drivers.kvm.vms = k.drivers.kvm.vms := by rfl) : HandlerEffect nr raw k u := by
  refine ⟨fun _ => .of_ttys ttys, fun sealed noKvm _ => ?_⟩
  refine ⟨fun _ => ⟨⟨fs, fun _ _ _ _ => by rw [back]⟩, ?_⟩, fun _ => pipes,
    fun _ => descs, fun _ => ?_⟩
  · exact sealed.same fs (by rw [back]) spaces
  · exact ⟨by simpa only [descs] using noKvm.files, by rw [vms]; exact noKvm.vms⟩

/-- Catalog row 34 blocks the caller and keeps all four observations. -/
theorem handlerFrame_pause : HandlerFrame 34 (fun _ => Pause.execute) := by
  intro raw ctx last out ran
  unfold Pause.execute block at ran
  obtain ⟨entry, c₁, getEntry, rest⟩ := run_bind_ok ran
  have same := (run_getSyscallEntry getEntry).1
  subst c₁
  obtain ⟨_, c₂, update, done_⟩ := run_bind_ok rest
  obtain ⟨tid, task, _, _, changed⟩ := run_modifyCurrentTask update
  cases done_
  rw [changed]
  exact HandlerEffect.of_fields

end ProvableZdr.Gate.Proof.Quiet
