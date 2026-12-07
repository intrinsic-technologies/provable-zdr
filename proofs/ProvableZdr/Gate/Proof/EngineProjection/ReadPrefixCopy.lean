import ProvableZdr.Gate.Proof.EngineProjection.ReadDestination
import ProvableZdr.Gate.TraceProofs.WritableReadPrefix

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.ReadDestination
open LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection LinuxUserProofs.VM

/-- Each page touched by a nonempty writable prefix contains a writable byte.
Private, read-only file mappings therefore cannot require a copy anywhere in that prefix. -/
private theorem noFilePrefix {sp : AddressSpace} {store : BackingStore} {addr len n : Nat}
    (regions : FileRegions sp) (nonempty : 0 < n)
    (within : n ≤ (sp.readPrefix store .write addr len).bytes.length) : NoFilePages sp addr n := by
  intro page lo hi m mapped
  let pos := max addr (page * BackingStore.pageSize)
  have inPage : pos / BackingStore.pageSize = page := by
    dsimp [pos,BackingStore.pageSize] at *
    omega
  have withinPos : pos - addr < n := by dsimp [pos,BackingStore.pageSize] at *; omega
  have byte := (privconst% ProvableZdr.Gate.TraceProofs.WritableReadPrefix LinuxUserProofs.EngineProjection.readPrefix_byte)
    sp store .write addr len (pos-addr) (by omega)
  rw [show addr+(pos-addr) = pos by dsimp [pos]; omega] at byte
  simp only [AddressSpace.readByte?,AddressSpace.resolve,AddressSpace.mappingAt?,inPage,mapped,
    Option.bind_some] at byte
  apply regions.privateReadOnly.noCopy mapped
  cases b : m.backing <;> cases w : m.permissions.write <;>
    simp [b,AddressSpace.Permissions.allows,w] at byte ⊢

/-- The regular-read transfer can always write the bytes its choice counted, including
a short prefix ending directly before an inaccessible file-backed page. -/
theorem writes {k : KernelData} {sp : AddressSpace} (addr : BitVec 64) (len : Nat)
    (regions : FileRegions sp) (selected : k.currentSpace? = some sp)
    (allocated : MappedPagesAllocated sp k.backing) (user : AddressSpace.isUserRange addr.toNat len = true)
    (bytes : List UInt8) (bound : bytes.length ≤ len)
    (within : bytes.length ≤ (sp.readPrefix k.backing .write addr.toNat len).bytes.length) :
    (sp.writeBytes k.backing addr.toNat bytes).isSome = true := by
  cases bytes with
  | nil => rfl
  | cons b bs =>
    let n := (b :: bs).length
    have clean : NoFilePages sp addr.toNat n := noFilePrefix regions (by simp [n]) within
    have fit : AddressSpace.isUserRange addr.toNat n = true := by
      simp only [AddressSpace.isUserRange,Bool.and_eq_true,decide_eq_true_eq] at user ⊢
      exact ⟨user.1,Nat.le_trans bound user.2⟩
    have ready := writablePrefix_of_allocated addr n selected fit allocated clean
    apply writeBytes_isSome_of_writable (length := n) selected ready clean (Nat.le_refl _)
    rw [readPrefix_take sp k.backing .write n len addr.toNat bound,List.length_take]
    exact Nat.le_min.mpr ⟨Nat.le_refl _,within⟩

end ProvableZdr.Gate.Proof.EngineProjectionCases.ReadDestination
