import ProvableZdr.Llama2c.Musl.Fmt.Region
import ProvableZdr.Llama2c.Compute.Forward.Buffer

namespace ProvableZdr.Llama2c.Compute.Forward
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- A single fixed-offset save in the forward frame. -/
structure Slot where
  off : Nat
  bits : Nat
  value : BitVec bits

namespace Slot

def save (sp : BitVec 64) (m : KernelData) (s : Slot) := memStore m (sp+BitVec.ofNat 64 s.off) s.value
def range (sp : BitVec 64) (s : Slot) : Range := (sp+BitVec.ofNat 64 s.off,s.bits/8)
def record (sp : BitVec 64) (m : KernelData) (slots : List Slot) := slots.foldl (save sp) m
def updated (off bits : Nat) (prev : BitVec bits) (s : Slot) : BitVec bits :=
  if s.off=off ∧ s.bits=bits then s.value.setWidth bits else prev

theorem frame (sp : BitVec 64) (m : KernelData) (slots : List Slot) :
    KeptBytes m (record sp m slots) (slots.map (range sp)) := by
  induction slots generalizing m with
  | nil => exact KeptBytes.refl ..
  | cons head tail ih =>
    exact (KeptBytes.store ..).trans (ih (save sp m head))

/-- A field is either saved at its complete width or untouched by this
    store. All checks depend only on the known frame offsets and widths. -/
def Valid (cap off bits : Nat) (s : Slot) : Prop :=
  0<s.bits/8 ∧ s.off+s.bits/8≤cap ∧ HMod.hMod s.bits 8=0 ∧ s.bits≤128 ∧
  ((s.off=off ∧ s.bits=bits) ∨ off+bits/8≤s.off ∨ s.off+s.bits/8≤off)

instance (cap off bits : Nat) (s : Slot) : Decidable (Valid cap off bits s) := by unfold Valid; infer_instance

/-- Recover a word across any sequence of full-word or disjoint fixed saves. -/
theorem load {m sp cap off bits} (region : Musl.Fmt.Region m sp cap) (fit : Fits off (bits/8) cap)
    (slots : List Slot) (ok : ∀ s∈slots, Valid cap off bits s) :
    memLoad (record sp m slots) (sp+BitVec.ofNat 64 off) bits =
      slots.foldl (updated off bits) (memLoad m (sp+BitVec.ofNat 64 off) bits) := by
  induction slots generalizing m with
  | nil => rfl
  | cons s rest ih =>
    have h := ok s (.head _)
    obtain ⟨positive,limit,mod,small,safe⟩ := h
    have one : memLoad (save sp m s) (sp+BitVec.ofNat 64 off) bits =
        updated off bits (memLoad m (sp+BitVec.ofNat 64 off) bits) s := by
      by_cases same : s.off=off ∧ s.bits=bits
      · obtain ⟨rfl,rfl⟩ := same
        simp only [updated,and_self,ite_true,BitVec.setWidth_eq]
        exact region.load_store_self s.off mod small limit positive s.value
      · simp only [updated, same,ite_false]
        exact region.load_store_apart off s.off s.value fit.ending limit fit.positive positive (safe.resolve_left same)
    exact (ih (region.store (sp+BitVec.ofNat 64 s.off) s.value) (fun t ht => ok t (.tail _ ht))).trans
      (congrArg (fun x => rest.foldl (updated off bits) x) one)

/-- Stack saves do not change a word in a separate mapping. -/
theorem outside {sp cap m a bits} (region : Musl.Fmt.Region m sp cap) (rd : Readable m a (bits/8))
    (apart : Apart m a (bits/8) sp cap) (slots : List Slot)
    (room : ∀ s∈slots, Fits s.off (s.bits/8) cap) :
    memLoad (record sp m slots) a bits=memLoad m a bits := by
  apply (frame sp m slots).load rd.1
  intro y hy
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hy
  have fit := room s hs
  exact region.apartOut apart s.off (s.bits/8) fit.ending fit.positive

end Slot
end ProvableZdr.Llama2c.Compute.Forward
