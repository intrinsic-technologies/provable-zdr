import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FileAtOpen
import ProvableZdr.Gate.Proof.Files.LoadCreateDescriptor
import ProvableZdr.Gate.Proof.Files.GoodCreatePresent
import ProvableZdr.Gate.Proof.Files.WeightsBirth
import ProvableZdr.Gate.Proof.Files.WeightsHistory
import ProvableZdr.Gate.Proof.Files.WeightsResultHistory
import ProvableZdr.Gate.Contracts.Receive.WrapperReplyKernel

/-! # The model file at the record point: the created file

At a creating open accepted by the gate, `createDescriptor_nonneg` identifies the fresh inode
and its descriptor. The edge's `OnlyModelFile` places this inode at 7. Its empty contents satisfy
the storage bound above the boot cursor.

The VM writer invariant of the new empty file needs every resident page of every address space
below the backing cursor: the premise `CreateSpacesAllocated`. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.FileAt
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Files
open scoped LinuxUserProofs.VM.FileTableOrder

/-- Supplied by the model-file kernel facts (`Files`). At the reply to PID 1's creating open in a
creating phase, every resident page of every address space lies below the backing cursor. -/
def CreateSpacesAllocated : Prop :=
  ∀ {h s w answers u es v c}, Invariant installed h s w →
    Invariant installed (h ++ [⟨s, .reply answers, u, es⟩]) u v →
    Engine.step P s (.reply answers) = .next u es → Creating h →
    (Edge.mk s (.reply answers) u es).call = some c → c.tid = pid1 → c.nr = 2 →
    c.args.arg1 = 0x4070ef → c.args.arg2 = 0x800c1 → c.args.arg3 = 0o444 →
    ∀ sid sp, u.external.space? sid = some sp → ∀ a p, VM.backingPage sp a = some p →
      p < u.external.backing.nextPage

/-- `CreateSpacesAllocated` with source facts at the reply's target. -/
def CreateSpacesAllocatedSrc : Prop :=
  ∀ {h s w answers u es v c}, Invariant installed h s w →
    Invariant installed (h ++ [⟨s, .reply answers, u, es⟩]) u v →
    SourceFacts (h ++ [⟨s, .reply answers, u, es⟩]) u →
    Engine.step P s (.reply answers) = .next u es → Creating h →
    (Edge.mk s (.reply answers) u es).call = some c → c.tid = pid1 → c.nr = 2 →
    c.args.arg1 = 0x4070ef → c.args.arg2 = 0x800c1 → c.args.arg3 = 0o444 →
    ∀ sid sp, u.external.space? sid = some sp → ∀ a p, VM.backingPage sp a = some p →
      p < u.external.backing.nextPage

/-- `CreateResultFileSrc`. -/
theorem createResultFile (spaces : CreateSpacesAllocatedSrc) : CreateResultFileSrc := by
  intro h s w answers u es v c inv src invU srcU step creating call pid nr c1 c2 c3 value selU
    small
  have only := (invU.edges ⟨s, .reply answers, u, es⟩ (by simp)).files
  have nonneg : 0 ≤ (u.regValue .rax).toInt := by
    rw [BitVec.toInt_eq_toNat_cond]
    split <;> omega
  obtain ⟨fs, parent, name, md, after⟩ := Files.good_create_effect inv.endpoint.pid1Process
    inv.endpoint.pid1Quiet step call pid nr c2 value nonneg only
  obtain ⟨fdU, cursor, unmapped⟩ :=
    createDescriptor_nonneg inv src.machine step call pid nr c1 c2 c3 value nonneg
  have fresh : s.external.freshFile = 7 := by
    have eight : u.external.fileSystem.nextFile = 8 := by rw [after]; rfl
    rw [cursor] at eight
    exact Nat.succ.inj eight
  have meta7 : u.external.fileSystem.metadata.get? 7 = some md := by
    rw [after]
    change ((_ : Std.TreeMap _ _ _).insert 7 md)[7]? = some md
    simp
  have contents7 : u.external.fileSystem.contents.get? 7 = some (FileContents.known 0 {}) := by
    rw [after]
    change ((_ : Std.TreeMap _ _ _).insert 7 (FileContents.known 0 {}))[7]? =
      some (FileContents.known 0 {})
    simp
  -- the VM writer invariant
  rw [fresh] at unmapped
  have vmInv : VM.FileWriteInvariant u.external 7 0 {} :=
    Files.weights_created_invariant invU contents7
      (spaces inv invU srcU step creating call pid nr c1 c2 c3) unmapped
  have storage : Files.WeightsStorage 222 u.external := by
    refine ⟨Files.reached_weights_cursor invU, fun size pages found => ?_⟩
    rw [contents7] at found
    cases found
    exact ⟨Nat.zero_le _, fun i page none => by simp at none⟩
  rw [fresh] at fdU
  exact ⟨createdOpen 7, md, 0, {}, fdU, rfl, createdOpen_writable 7, rfl, meta7, vmInv, storage⟩

end ProvableZdr.Gate.Proof.Pid1Entries.FileAt
