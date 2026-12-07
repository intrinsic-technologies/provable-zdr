import ProvableZdr.Llama2c.Calls.Retained
import ProvableZdr.Llama2c.Calls.HeapHere
import ProvableZdr.Llama2c.Musl.Stdio.RegularChange

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

private abbrev LinkedAt (ptr : Ptr) (off : Nat) : Range := (ptr+BitVec.ofNat 64 off,8)

/-- A concrete FILE modification can touch either side of the two list links. -/
def CheckpointFilePart (ptr : Ptr) (x : Range) : Prop :=
  Within x (ptr,allocationBytes) ∧ (x.1.toNat+x.2≤ptr.toNat+104 ∨ ptr.toNat+120≤x.1.toNat)

def CheckpointWrite (ptr rsp : Ptr) (above : Nat) (x : Range) : Prop :=
  Within x (windowRange rsp 2208 above) ∨ CheckpointFilePart ptr x ∨ x=(0x4180ac,4)

theorem regularWrites {ptr rsp m above ws} (w : Window m rsp 2208 above)
    (limit : ptr.toNat+allocationBytes≤Memory.userLimit)
    (offStack : NumDisjoint (ptr,allocationBytes) (windowRange rsp 2208 above))
    (below : dataBase+dataLen≤rsp.toNat-2208)
    (dataOff : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (ptr,allocationBytes))
    (errOff : NumDisjoint (0x4180ac,4) (ptr,allocationBytes))
    (parts : ∀ x∈ws, CheckpointWrite ptr rsp above x) :
    RegularRetained m ptr [⟨ptr,.checkpoint⟩] ws := by
  let data : Range := (BitVec.ofNat 64 dataBase,dataLen)
  let alloc : Range := (ptr,allocationBytes)
  have self (x : Range) : Within x x := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have stack : NumDisjoint data (windowRange rsp 2208 above) := by
    left; change dataBase+dataLen≤_; rwa [w.base]
  have dlo : data.1.toNat+data.2≤Memory.userLimit := by decide
  have low {x : Range} (hx : x∈ws) : x.1.toNat+x.2≤Memory.userLimit := by
    rcases parts x hx with inside|⟨f,_⟩|rfl
    · exact Nat.le_trans inside.2 w.read.1
    · exact Nat.le_trans f.2 limit
    · decide
  have stat {p : Ptr} {n : Nat} (sub : Within (p,n) data) {x : Range} (hx : x∈ws) :
      Apart m p n x.1 x.2 := by
    apply w.injective.apart (Nat.le_trans sub.2 dlo) (low hx)
    rcases parts x hx with inside|⟨f,_⟩|rfl
    · exact NumDisjoint.within sub inside stack
    · exact NumDisjoint.within sub f dataOff
    · exact NumDisjoint.within sub (self _) (show NumDisjoint data (0x4180ac,4) by left; decide)
  have different {p : Ptr} (sub : Within (p,1) data) : ptr≠p := by
    intro eq
    have cross := NumDisjoint.within sub (show Within (ptr,1) alloc from ⟨Nat.le_refl _,Nat.add_le_add_left (by decide : 1≤allocationBytes) _⟩) dataOff
    change p.toNat+1≤ptr.toNat ∨ ptr.toNat+1≤p.toNat at cross
    rw [eq] at cross; omega
  refine ⟨⟨different (by unfold Within; decide),different (by unfold Within; decide),different (by unfold Within; decide)⟩,
    fun r hr x hx => stat (p:=r.1) (n:=r.2/8) (globalWords_in r hr) hx,?_,?_⟩
  · intro p mem ne x hx
    rcases mem with rfl|rfl|rfl|⟨f,hf,rfl⟩
    · exact stat (by unfold Within; decide) hx
    · exact stat (by unfold Within; decide) hx
    · exact stat (by unfold Within; decide) hx
    · obtain rfl := List.mem_singleton.mp hf; exact (ne rfl).elim
  · intro slot member off offset x hx
    obtain rfl := List.mem_singleton.mp member
    have o : off=104 ∨ off=112 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using offset
    have addr := toNat_add_ofNat limit (i:=off) (by rcases o with rfl|rfl <;> decide)
    have sub : Within (LinkedAt ptr off) alloc := by
      change ptr.toNat≤(ptr+BitVec.ofNat 64 off).toNat ∧ (ptr+BitVec.ofNat 64 off).toNat+8≤ptr.toNat+1264
      rw [addr]; omega
    apply w.injective.apart (Nat.le_trans sub.2 limit) (low hx)
    rcases parts x hx with inside|⟨_,gap⟩|rfl
    · exact NumDisjoint.within sub inside offStack
    · change (ptr+BitVec.ofNat 64 off).toNat+8≤x.1.toNat ∨ x.1.toNat+x.2≤(ptr+BitVec.ofNat 64 off).toNat
      rw [addr]; omega
    · exact NumDisjoint.within sub (self _) errOff.symm

end ProvableZdr.Llama2c.ReadCheckpoint
