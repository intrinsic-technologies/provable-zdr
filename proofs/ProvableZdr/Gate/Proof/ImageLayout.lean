import LinuxUserProofs.VM.LoadImage
import ProvableZdr.Gate.Contracts.Boot.Image
import LinuxUserProofs.VM.Launch

namespace ProvableZdr.Gate.Proof.Control
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- The reference is the image built by the successful boot at the head of this
history, with that boot's actual stack and backing allocation. All twelve
PT_LOADs are covered, including the library arenas and the gate's private BSS. -/
structure ImageLayout (h : List Edge) (s : KernelState) : Prop where
  taskSpace : ∀ t, s.external.task? pid1 = some t → t.space = ⟨0⟩
  source : ∃ (arg : Loader.Input) (config : Loader.Launch) (choice : Loader.Choice) (cur : AddressSpace),
    (h.head?.map (·.before)).getD s = Loader.build P Qemu.image arg config choice pid1 ∧
    s.external.space? ⟨0⟩ = some cur ∧
    let initial := Loader.image Qemu.image arg config choice
    initial.backing.nextPage ≤ s.external.backing.nextPage ∧
    ∀ segment ∈ Qemu.image.loads, ∀ offset < segment.memsz,
      cur.mappingAt? (segment.vaddr + offset) = initial.space.mappingAt? (segment.vaddr + offset) ∧
      (segment.permissions.write = false → offset < segment.filesz →
        cur.readByte? s.external.backing .read (segment.vaddr + offset) =
          initial.space.readByte? initial.backing .read (segment.vaddr + offset))

private theorem loadedLayout {arg config choice s}
    (h : Loader.load P Qemu.image arg config choice pid1 = .ok s) : ImageLayout [] s := by
  rw [VM.load_ok_eq_build h Qemu.image_static]
  obtain ⟨t, found, _, sid, _⟩ := VM.build_task Qemu.image arg config choice pid1 none
  refine ⟨?_, arg, config, choice, _, rfl, VM.build_space .., Nat.le_refl _, fun _ _ _ _ => ⟨rfl, fun _ _ => rfl⟩⟩
  intro other lookup
  cases Option.some.inj (found.symm.trans lookup)
  exact sid

theorem ImageLayout.boot {b s} (ok : sBoot installed gateElf b = some s) : ImageLayout [] s := by
  unfold sBoot at ok
  rw [Qemu.read_image] at ok
  exact loadedLayout (LinuxLemmas.loadInit_ok (LinuxLemmas.loadInit_ok_of_some ok))

end ProvableZdr.Gate.Proof.Control
