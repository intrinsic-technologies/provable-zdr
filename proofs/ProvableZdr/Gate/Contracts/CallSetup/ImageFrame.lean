import ProvableZdr.Gate.Proof.SegmentLayout
import LinuxUserProofs.Step.TwoProcessFrame
import LinuxUserProofs.VM.LoadStack

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUser.Loader LinuxUserProofs

/-- Bytes for which the reached image retains the loader's original page mapping. -/
def inSegment (a : Nat) : Prop :=
  ∃ seg ∈ Qemu.image.loads, ∃ off < seg.memsz, a = seg.vaddr + off

private theorem initialPage {space : AddressSpace} {a : Nat} {p : Nat × Nat}
    (loc : LinuxUserProofs.Memory.location space a = some p) :
    (space.pages[a / BackingStore.pageSize]?).bind (·.backing) = some p.1 := by
  unfold LinuxUserProofs.Memory.location AddressSpace.resolve AddressSpace.mappingAt?
    AddressSpace.mapping? at loc
  cases pg : space.pages[a / BackingStore.pageSize]? with
  | none => simp [pg, bind, Option.bind] at loc
  | some d =>
    cases reg : space.region? (a / BackingStore.pageSize) with
    | none => simp [pg, reg, bind, Option.bind] at loc
    | some region =>
      rcases region with ⟨base,r⟩
      cases back : d.backing with
      | none => simp [pg, reg, AddressSpace.Region.mapping, back, bind, Option.bind] at loc
      | some bp =>
        simp [pg, reg, AddressSpace.Region.mapping, back, bind, Option.bind] at loc
        subst p
        simp [back]

theorem image_separate {h s space} (layout : Control.ImageLayout h s)
    (vm : s.external.space? ⟨0⟩ = some space) {a b : Nat}
    (left : inSegment a) (right : inSegment b) (ne : a ≠ b) :
    TwoProcessFrame.SeparatedAt space space a b := by
  obtain ⟨arg, config, choice, cur, _, found, _, kept⟩ := layout.source
  cases Option.some.inj (vm.symm.trans found)
  let initial := Loader.image Qemu.image arg config choice
  have mapped {x} (hx : inSegment x) : space.mappingAt? x = initial.space.mappingAt? x := by
    obtain ⟨seg, member, off, inside, rfl⟩ := hx
    exact (kept seg member off inside).1
  have loc {x} (hx : inSegment x) :
      LinuxUserProofs.Memory.location space x = LinuxUserProofs.Memory.location initial.space x := by
    simp only [LinuxUserProofs.Memory.location, AddressSpace.resolve, mapped hx]
  intro place l r
  rw [loc left] at l
  rw [loc right] at r
  have pages := VM.image_page_backing_injective Qemu.image arg config choice
    _ _ _ (initialPage l) (initialPage r)
  have offsets := (LinuxUserProofs.Memory.location_offset_eq _ _ _ l).symm.trans
    (LinuxUserProofs.Memory.location_offset_eq _ _ _ r)
  simp only [BackingStore.pageSize] at pages offsets
  omega

theorem gateBss {a : Nat} (lo : 0x408000 ≤ a) (hi : a < 0x554728) : inSegment a := by
  let seg : LoadSegment := ⟨6, 0, 0x408000, 0, 0x14c728, 4096⟩
  refine ⟨seg, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))), a-0x408000, ?_, ?_⟩
  · change _ < 0x14c728; omega
  · change a = 0x408000 + _; omega

end ProvableZdr.Gate.Proof.CallSetup
