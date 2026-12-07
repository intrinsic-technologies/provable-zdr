import ProvableZdr.Mallocng.MemOps

/-! The single mask store made when a group's available mask is nonzero. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (NumDisjoint AllInjective)

def setAvail (a : BitVec 64) (mask : BitVec 32) (x : Meta) : Meta :=
  if x.addr = a then { x with avail := mask } else x

theorem setAvail_shape (a : BitVec 64) (mask : BitVec 32) (x : Meta) : SameShape x (setAvail a mask x) := by
  unfold setAvail
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem setAvail_mem {E H m} (layout : HeapLayout E H) (mem : HeapMem E m H)
    (inj : AllInjective m) {g : Meta} (hg : g ∈ H.metas) (mask : BitVec 32) :
    HeapMem E (memStore m (g.addr + 24) mask) (H.updMetas (setAvail g.addr mask)) := by
  have member : g.addr ∈ H.metaAddrs ++ H.freeAddrs := List.mem_append_left _ (List.mem_map_of_mem hg)
  have low := layout.struct_low member
  have off (k : Nat) (hk : k < 40) : (g.addr + BitVec.ofNat 64 k).toNat = g.addr.toNat + k :=
    toNat_add_small (by unfold metaBytes Memory.userLimit at *; omega)
  have e8 : (g.addr + 8).toNat = _ := off 8 (by decide)
  have e16 : (g.addr + 16).toNat = _ := off 16 (by decide)
  have e24 : (g.addr + 24).toNat = _ := off 24 (by decide)
  have e28 : (g.addr + 28).toNat = _ := off 28 (by decide)
  have e32 : (g.addr + 32).toNat = _ := off 32 (by decide)
  refine HeapMem.storeField layout mem inj hg (setAvail_shape g.addr mask)
    (fun y hy => by unfold setAvail; simp [show y.addr ≠ g.addr by simpa using hy]) (w := 4)
    (by decide) (by rw [e24]; omega) (by rw [e24]; unfold metaBytes; omega) fun f hf => ?_
  have updated : setAvail g.addr mask g = { g with avail := mask } := by simp [setAvail]
  rw [updated] at hf
  simp only [HeapState.metaFieldsOf, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact Or.inr ⟨rfl, rfl, setWidth_32 _⟩
    | refine Or.inl ⟨by simp [HeapState.metaFieldsOf], ?_⟩
      simp only [NumDisjoint, Field.range]
      omega

end ProvableZdr.Mallocng.AllocSlot
