import ProvableZdr.Gate.Proof.ImageLayout
import ProvableZdr.Gate.Proof.ScrubProgress
import LinuxUserProofs.VM.LoadStack

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Loader LinuxUserProofs

/-- The first ELF segment separates the low pages from the initial stack.
The segment fold leaves both pages of the initially empty space untouched. -/
theorem boot_image_low_pages {input launch choice}
    (possible : Choice.Possible choice Qemu.image)
    (accepted : Loader.failure Qemu.image input launch choice = none)
    (p : Nat) (small : p < 3) :
    (Loader.image Qemu.image input launch choice).space.pages[p]? = none := by
  let first : LoadSegment := ⟨5, 0x1000, 0x100000, 0x1ce9f, 0x1ce9f, 4096⟩
  have apart := (VM.segments_of_failure accepted first List.mem_cons_self).2
  rw [VM.bias_eq_zero (by decide : Qemu.image.type ≠ ET_DYN)] at apart
  have above : 0x100000 < choice.stackTop := by
    have range := possible.stackRange
    have large : (stackRandomPages + 2)*pageSize + 0x100000 < taskSize := by decide
    omega
  have starts : (first.shift 0).pages.1 = 0x100000 := by decide
  have «ends» : 0x100000 < (first.shift 0).pages.2 := by decide
  rw [starts] at apart
  have upper : p < (layout Qemu.image input launch choice).bottom / pageSize := by
    change ¬ (_ ∧ 0x100000 < choice.stackTop ∧ _) at apart
    change p < _ / 4096
    omega
  have low : ∀ seg ∈ Qemu.image.loads, 0x3000 ≤ pageStart seg.vaddr := by decide +kernel
  rw [VM.image_eq_stack]
  have keep := VM.foldl_page_eq Qemu.image Qemu.image.loads (VM.stackImage Qemu.image input launch choice) p
  rw [← Qemu.foldl_unshifted choice] at keep
  rw [keep]
  · unfold VM.stackImage
    rw [VM.mapFresh_page_eq _ _ _ _ _ _ _ _ (Or.inl upper)]
    rfl
  · intro seg mem
    refine ⟨(VM.segments_of_failure accepted seg mem).1, Or.inl ?_⟩
    show p * 4096 < pageStart seg.vaddr
    have := low seg mem
    omega

private theorem loaded_low_pages {input launch choice s}
    (possible : Choice.Possible choice Qemu.image)
    (loaded : (Loader.load P Qemu.image input launch choice pid1).toOption = some s)
    (a : Nat) (hi : a < 0x3000) : Control.gateByte s a = none := by
  cases ran : Loader.load P Qemu.image input launch choice pid1 with
  | error err => simp [ran,Except.toOption] at loaded
  | ok u =>
    obtain rfl : u = s := by simpa [ran,Except.toOption] using loaded
    obtain ⟨accepted,rfl⟩ := VM.load_ok ran Qemu.image_static
    obtain ⟨t,found,_,sid,_⟩ := VM.build_task Qemu.image input launch choice pid1 none
    have page := boot_image_low_pages possible accepted (a / 4096) (by omega)
    have absent : (Loader.image Qemu.image input launch choice).space.mappingAt? a = none := by
      simpa [AddressSpace.mappingAt?,AddressSpace.mapping?,Std.TreeMap.get?_eq_getElem?,
        BackingStore.pageSize,page]
    simp [Control.gateByte,found,sid,VM.build_space,AddressSpace.readByte?,AddressSpace.resolve,
      absent,bind,Option.bind]

theorem boot_low_pages {b s} (ok : BootOk installed gateElf b)
    (loaded : sBoot installed gateElf b = some s) :
    ∀ a, 0x1000 ≤ a → a < 0x3000 → Control.gateByte s a = none := by
  obtain ⟨_,_,_,image,read,possible⟩ := ok
  rw [Qemu.read_image] at read
  cases Except.ok.inj read
  unfold sBoot at loaded
  rw [Qemu.read_image] at loaded
  intro a _ hi
  have ran := LinuxLemmas.loadInit_ok (LinuxLemmas.loadInit_ok_of_some loaded)
  exact loaded_low_pages possible (by rw [ran]; rfl) a hi

end ProvableZdr.Gate.Proof
