import ProvableZdr.Gate.CryptoBridge.Mapping
import ProvableZdr.Gate.CryptoBridge.Footprint
import LinuxUserProofs.Lift.Eval
import ProvableZdr.Gate.Proof.ImageLayout
import LinuxUserProofs.VM.StackGrowth

namespace ProvableZdr.Gate.Proof.Control
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Every resident virtual page in space zero has an allocated, unique backing
page. The bound also applies to pages outside the linked ELF segments. -/
structure BackingPages (space : AddressSpace) (next : Nat) : Prop where
  allocated : ∀ (page bp : Nat), (space.pages[page]?).bind (·.backing) = some bp → bp < next
  unique : ∀ (a b bp : Nat), (space.pages[a]?).bind (·.backing) = some bp →
    (space.pages[b]?).bind (·.backing) = some bp → a = b

def PrivateBacking (s : KernelState) : Prop := ∀ space, s.external.space? ⟨0⟩ = some space →
  BackingPages space s.external.backing.nextPage

theorem BackingPages.separate {space next} (pages : BackingPages space next) :
    CryptoBridge.SeparateBacking space := by
  intro a b loc left right
  have page := pages.unique _ _ loc.1 (VM.location_backing_page left) (VM.location_backing_page right)
  have off := (LinuxUserProofs.Memory.location_offset_eq _ _ _ left).symm.trans
    (LinuxUserProofs.Memory.location_offset_eq _ _ _ right)
  simp only [BackingStore.pageSize] at page off
  omega

theorem PrivateBacking.boot {b s} (loaded : sBoot installed gateElf b = some s) : PrivateBacking s := by
  obtain ⟨arg, config, choice, _, initial, _⟩ := (ImageLayout.boot loaded).source
  change s = Loader.build P Qemu.image arg config choice pid1 at initial
  subst s
  intro space mapped
  rw [VM.build_space] at mapped
  cases mapped
  exact ⟨VM.image_backing_allocated Qemu.image arg config choice,
    VM.image_page_backing_injective Qemu.image arg config choice⟩

theorem PrivateBacking.of_frame {s u : KernelState} (old : PrivateBacking s)
    (space : u.external.space? ⟨0⟩ = s.external.space? ⟨0⟩)
    (alloc : s.external.backing.nextPage ≤ u.external.backing.nextPage) : PrivateBacking u := by
  intro vm found
  have prior := old vm (space ▸ found)
  exact ⟨fun p bp h => Nat.lt_of_lt_of_le (prior.allocated p bp h) alloc, prior.unique⟩

end ProvableZdr.Gate.Proof.Control
