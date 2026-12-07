import ProvableZdr.Gate.CryptoBridge.Walk.RawReach
import ProvableZdr.Gate.Proof.Crypto.KeyWatched
import X86Proofs.Refine.Field

namespace ProvableZdr.Gate.Proof.Crypto
open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open CryptoBridge
attribute [local instance] bodyBindings

private theorem applyWrites_at {r p : RamState} {addr : BitVec 64} (ws : List Write)
    (eq : r.external[addr]? = p.external[addr]?) :
    (applyWrites r ws).external[addr]? = (applyWrites p ws).external[addr]? := by
  induction ws generalizing r p with
  | nil => exact eq
  | cons w _ ih =>
    rw [applyWrites_cons, applyWrites_cons]
    apply ih
    rcases w with @⟨n,dst,v⟩
    cases dst <;> first | exact eq | exact Refine.memStore_getElem?_congr _ _ (.inr eq)

/-- The two physical runs agree on every low byte, including absent bytes and
the identity page tables. Each owned transition applies the same decoded writes. -/
theorem KeyReach.readLow {text} {table : BodyTable text} {inside b s initial im j r p k}
    {v : EntryView s initial} (fp : Footprint v im)
    (reach : KeyReach table inside b v.watch initial (runnerRAM v) s j r p k)
    (addr : BitVec 64) (low : addr.toNat < 2^32) : p.external[addr]? = r.external[addr]? := by
  induction reach with
  | entry => exact runnerRAM_read fp addr low
  | peer _ _ _ ih => exact ih
  | owned _ _ _ _ _ _ _ full small _ ih =>
    rw [small, full]
    exact applyWrites_at _ ih

private theorem offset_low {addr : BitVec 64} {size i : Nat} (bound : addr.toNat + size ≤ 2^32)
    (index : i < size) : (addr + BitVec.ofNat 64 i).toNat < 2^32 := by
  have eq : addr + BitVec.ofNat 64 i = BitVec.ofNat 64 (addr.toNat+i) := by simp only [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : addr.toNat+i < 2^64)]
  omega

/-- Read and write guards on low RAM transfer from the selected physical run
to the restricted run at each reached tick, including after peer decisions. -/
theorem KeyReach.rawPermissions {text} {table : BodyTable text} {inside b s initial im j r p k}
    {v : EntryView s initial} (fp : Footprint v im)
    (reach : KeyReach table inside b v.watch initial (runnerRAM v) s j r p k)
    (addr : BitVec 64) (size : Nat) :
    (MemReadable r addr size ↔ MemReadable p addr size) ∧
    (DataWritable r addr size ↔ DataWritable p addr size) := by
  have cells (bound : addr.toNat + size ≤ 2^32) (i : Nat) (hi : i < size) :=
    reach.readLow fp (addr + BitVec.ofNat 64 i) (offset_low bound hi)
  constructor
  · constructor <;> intro h <;> refine ⟨h.low, fun i hi => ?_⟩
    · rw [cells h.low i hi]; exact h.mem i hi
    · rw [← cells h.low i hi]; exact h.mem i hi
  · constructor <;> intro h <;> refine ⟨h.low, fun i hi => ?_, h.safe⟩
    · rw [cells h.low i hi]; exact h.mem i hi
    · rw [← cells h.low i hi]; exact h.mem i hi

end ProvableZdr.Gate.Proof.Crypto
