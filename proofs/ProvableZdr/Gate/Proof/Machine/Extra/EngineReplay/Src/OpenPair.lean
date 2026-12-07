import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.OpenAbi
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.OpenHandler
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.LiveSiteExtra
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReturnEvent

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.FileTable LinuxUserProofs.VM LinuxUserProofs.EngineProjection

/-- A table holds at least 64 descriptors, so below that limit it never grows. -/
theorem open_no_growth {table : FileTable} {limit : Nat} {ceiling : Option Nat} (small : limit ≤ 64) (error : GrowthError) :
    ¬ DescriptorReservationFailureAllowed table limit ceiling 0 (.growthFailed error) := by
  rintro ⟨below, grown⟩
  have need : table.mayNeedGrowthAt (table.lowestFreeFrom 0) = true := by
    cases error with
    | outOfMemory => exact grown
    | refused => exact (Bool.and_eq_true_iff.mp grown).1
  have least : 64 ≤ table.minCapacity := by
    unfold FileTable.minCapacity
    dsimp only
    have base : 64 ≤ max FileTable.initialCapacity table.highWaterMark := Nat.le_max_left 64 _
    split
    · exact Nat.le_trans base (Nat.le_max_left _ _)
    · exact base
  have reach : table.minCapacity ≤ table.lowestFreeFrom 0 := of_decide_eq_true need
  have under : table.lowestFreeFrom 0 < limit := below
  exact absurd (Nat.lt_of_lt_of_le under small) (Nat.not_lt_of_le (Nat.le_trans least reach))

theorem openStarted (k : KernelData) (r : Open.Resources) (p mode : BitVec 64) (path : List UInt8) :
    Open.startsWalk k r (openRequest p mode) path = true := by
  simp [Open.startsWalk, PathInit.lookupStart, openRequest, Open.Request.build]

theorem openReadOnly (p mode : BitVec 64) : (openRequest p mode).modifies = false := by
  change (openRequest 0 0).modifies = false
  decide +kernel

theorem openOrdinary (p mode : BitVec 64) (md : FileMetadata) (device inUse : Bool) :
    Open.afterLookupDeterministicError (openRequest p mode) md device inUse = none := by
  have flags := openRequest_flags p mode
  have writes : (openRequest p mode).writes = false := by change (openRequest 0 0).writes = false; decide +kernel
  have keeps : (openRequest p mode).truncates device = false := by
    change (openRequest 0 0).truncates device = false
    cases device <;> decide +kernel
  have access : ((openRequest p mode).flags &&& OpenFlags.O_ACCMODE == OpenFlags.O_WRONLY) = false ∧
      ((openRequest p mode).flags &&& OpenFlags.O_ACCMODE == OpenFlags.O_RDWR) = false := by
    rw [flags]; exact ⟨by decide +kernel, by decide +kernel⟩
  simp only [Open.afterLookupDeterministicError, writes, keeps, access.1, access.2, Bool.false_and, Bool.or_self,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte]


end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
