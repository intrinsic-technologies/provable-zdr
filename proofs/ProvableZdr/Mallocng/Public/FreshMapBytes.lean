import ProvableZdr.Mallocng.Public.MapPhases
import ProvableZdr.Mallocng.AllocSlot.GroupMapView

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (NumDisjoint)
open ProvableZdr.Llama2c.Basic.Space (Outside RegionsOk)
open AllocSlot (groupRegion)

def MapFreshBytes (m : KernelData) (extra : List Region) := ∀ r∈extra, ∀ a : BitVec 64,
  InRange r.range a.toNat → Field.Holds m ⟨a,1,0⟩

theorem fresh_mapping_bytes {m : KernelData} {t : Task} {sp : AddressSpace}
    (cur : m.currentTask?=some t) (found : m.space? t.space=some sp) (ok : RegionsOk sp)
    {base : BitVec 64} {pages : Nat} (place : AllocSlot.GroupPlacement m base pages) (owner : BitVec 64) :
    MapFreshBytes (m.mapFreshPages t.space (base.toNat/4096) pages ⟨true,true,false⟩)
      [groupRegion base owner pages] := by
  intro r hr a hit;obtain rfl := List.mem_singleton.mp hr
  have inside := (place.inside a.toNat).mpr hit
  have low : a.toNat+1≤Memory.userLimit := by
    have cap := place.ceiling;have hi := hit.2
    change a.toNat<base.toNat+pages*4096 at hi
    exact Nat.le_trans (by omega) (Nat.le_trans cap (by decide))
  let perms : AddressSpace.Permissions := ⟨true,true,false⟩
  have read := ProvableZdr.Llama2c.Basic.Space.fresh_readable cur found ok (base.toNat/4096) pages perms rfl low
    (fun j hj => by
      have zero : j=0 := by omega
      simpa only [zero,Nat.add_zero] using inside)
  have byte := ProvableZdr.Llama2c.Basic.Space.fresh_byte cur found ok (base.toNat/4096) pages perms (a:=a) (by omega) inside
  refine ⟨read,?_⟩
  change memLoad _ a 8=0
  apply memLoad_eq_of_memByte (by decide)
  intro j hj;obtain rfl : j=0 := by omega
  simpa using (byte.trans (by decide : (0:UInt8)=storedByte (0:BitVec 8) 0))

theorem MapFreshBytes.phase {m z W extra} (old : MapFreshBytes m extra) (phase : WrapperPhase m z W)
    (sep : ∀ w∈W, ∀ r∈extra,NumDisjoint r.range w) : MapFreshBytes z extra := by
  intro r hr a hit
  apply AM.cm_holds phase.frame (old r hr a hit) (by simp)
  intro j hj w hw;change j<1 at hj
  obtain rfl : j=0 := by omega
  have apart := sep w hw r hr
  unfold NumDisjoint at apart;unfold InRange at hit;dsimp only at *;omega

theorem MapFreshBytes.kept {m z W extra} (old : MapFreshBytes m extra) (kb : ProvableZdr.Llama2c.KeptBytes m z W)
    (inj : ProvableZdr.Llama2c.AllInjective m) (sep : ∀ w∈W, w.1.toNat+w.2≤Memory.userLimit ∧ ∀ r∈extra,NumDisjoint r.range w) :
    MapFreshBytes z extra := by
  intro r hr a hit
  have field := old r hr a hit
  apply field.of_kept inj kb
  intro w hw;refine ⟨(sep w hw).1,?_⟩
  have apart := (sep w hw).2 r hr
  change a.toNat+1≤w.1.toNat ∨ w.1.toNat+w.2≤a.toNat
  unfold NumDisjoint at apart;unfold InRange at hit;omega

end ProvableZdr.Mallocng.Malloc.Public
