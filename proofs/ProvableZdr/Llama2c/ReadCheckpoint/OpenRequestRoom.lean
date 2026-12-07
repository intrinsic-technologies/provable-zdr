import ProvableZdr.Llama2c.ReadCheckpoint.OpenEntryStores
import ProvableZdr.Llama2c.Calls.Window
import ProvableZdr.Llama2c.Musl.Stdio.FopenSpec
import ProvableZdr.Llama2c.ReadCheckpoint.ReopenDescriptor
import LinuxUserProofs.Memory.AddressSpace

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng
open LinuxUserProofs.Memory

/-- Replacing bytes away from the path preserves the path word and the state
needed to dispatch open, including its accessible prefix. -/
theorem kernelRoomKept {m m' : KernelData} {W : List Range} {p : Ptr} {token : Bool}
    (r : OpenEntry.KernelRoom m p token) (fr : KeptBytes m m' W)
    (away : ∀ x ∈ W, Apart m p 8 x.1 x.2) : Nonempty (OpenEntry.KernelRoom m' p token) := by
  obtain ⟨b,hb⟩ := fr.eq
  subst m'
  have sp : Memory.space m = r.space := by simp [Memory.space,r.selected]
  have lim : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
  have low := Nat.le_trans r.path.low lim
  have atByte (i : Nat) (hi : i < 8) :
      Memory.byte r.space b (p.toNat+i) = Memory.byte r.space m.backing (p.toNat+i) := by
    have addr := toNat_add_ofNat low hi
    have e := fr.bytes (p+BitVec.ofNat 64 i) (by rw [addr]; omega) (by
      intro x hx j hj l hl cell one two
      obtain rfl : j = 0 := by omega
      exact away x hx i hi l hl cell (by simpa using one) two)
    rw [memByte_kernel _ _ (by rw [addr]; omega), memByte_kernel _ _ (by rw [addr]; omega), addr] at e
    change Memory.byte (Memory.space m) b _ = Memory.byte (Memory.space m) m.backing _ at e
    rwa [sp] at e
  apply kernelBacking b r
  refine ⟨r.path.low, readByte?_transfer r.path.slash (by simpa using atByte 0 (by decide)),
    readByte?_transfer r.path.name (atByte 1 (by decide)), readByte?_transfer r.path.nul (atByte 2 (by decide)), ?_⟩
  have alloc : b.allocated = m.backing.allocated := by
    funext page
    simp only [BackingStore.allocated, show b.nextPage = m.backing.nextPage from fr.nextPage]
  simpa only [accessiblePrefix_eq_accessiblePrefixScan, accessiblePrefixScan, alloc] using r.path.word

/-- The release argv path is above the reader's entry stack pointer. Every
store leading to the actual open request ends at or below that pointer. -/
theorem checkpointKernelRoom {c above}
    (w : Window c.mem c.rsp 1216 above) (r : OpenEntry.KernelRoom c.mem (word c.args 7) false)
    (pathAbove : c.rsp.toNat ≤ (word c.args 7).toNat) :
    Nonempty (OpenEntry.KernelRoom (Fopen.input (atFopen c)) (word c.args 7) false) := by
  let child := atFopen c
  have frame := (entryFrame c).trans (StackWords.save_kept child (OpenEntry.requestSpills child) child.mem)
  apply kernelRoomKept r frame
  intro x hx
  have below : x.1.toNat+x.2 ≤ c.rsp.toNat := by
    rcases List.mem_append.mp hx with prior | later
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp prior
      have bounds : ∀ k ∈ entryOffsets, 8 ≤ k ∧ k ≤ 96 := by decide
      obtain ⟨lo,hi⟩ := bounds k hk
      dsimp only
      rw [w.at_ (by omega)]
      have := w.low
      omega
    · obtain ⟨⟨i,z⟩,_,rfl⟩ := List.mem_map.mp later
      have hi : i.val < 15 := i.isLt
      dsimp only
      change (c.rsp - BitVec.ofNat 64 96 - BitVec.ofNat 64 (8*i.val)).toNat + 8 ≤ c.rsp.toNat
      rw [BitVec.sub_sub, ← BitVec.ofNat_add, w.at_ (by omega)]
      have := w.low
      omega
  have low := w.high
  exact w.injective.apart (Nat.le_trans r.path.low (by decide)) (by omega) (.inr (Nat.le_trans below pathAbove))

end ProvableZdr.Llama2c.ReadCheckpoint
