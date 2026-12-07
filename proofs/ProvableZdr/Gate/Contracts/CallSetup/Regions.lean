import ProvableZdr.Gate.Contracts.CallSetup.Transport
import ProvableZdr.Gate.Contracts.CallSetup.View
import ProvableZdr.Gate.Proof.SegmentLayout

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUser.Loader LinuxUserProofs X86 Crypto

theorem selected_space {s : KernelState} (ref : KernelData.UserExecution s.external pid1) :
    LinuxUserProofs.Memory.space s.external = ref.space := by
  have pid : s.external.task? pid1 = some ref.task := (Option.some_get ref.present).symm
  have vm : s.external.space? ref.task.space = some ref.space := (Option.some_get ref.spacePresent).symm
  simp only [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?,
    ref.selected, Option.bind_some, pid, vm, Option.getD_some]

theorem segment_present {h s space} (layout : Control.ImageLayout h s)
    (vm : s.external.space? ⟨0⟩ = some space) {seg : LoadSegment} (member : seg ∈ Qemu.image.loads)
    (allow : seg.permissions.allows .read = true) {off} (within : off < seg.memsz) :
    (space.readByte? s.external.backing .read (seg.vaddr + off)).isSome := by
  obtain ⟨cur,m,bp,found,mapped,back,perms,_,_⟩ := layout.segment member within
  cases Option.some.inj (vm.symm.trans found)
  simp [AddressSpace.readByte?, AddressSpace.resolve, mapped, back, perms, allow]

theorem reserved_pages {h e im ret} (m : Control.MachineControl h e.before) (call : CryptoCall im e ret)
    (ref : KernelData.UserExecution e.before.external pid1) :
    ∀ a : BitVec 64, readable e.after ref.space a → a.toNat < 0x1000 ∨ 0x3000 ≤ a.toNat := by
  have pid : e.before.external.task? pid1 = some ref.task := (Option.some_get ref.present).symm
  have vm : e.before.external.space? ref.task.space = some ref.space := (Option.some_get ref.spacePresent).symm
  have selected := active call
  have low := m.dispatcher.low _ (Control.activeContext selected.1 selected.2) _ _ call.call
  intro a present
  apply Classical.byContradiction
  intro bad
  have denied := low a.toNat (by omega) (by omega)
  have user : AddressSpace.isUserAddress a.toNat = true := decide_eq_true (show a.toNat < 2^47-4096 by omega)
  simp [Control.gateByte, pid, vm, user] at denied
  have rd := present.2
  rw [read_present ref.space e.before.external.backing e.after.external.backing, denied] at rd
  contradiction

theorem readable_range {e : Edge} {space : AddressSpace} {base n : Nat} (lo : base + n ≤ 2^32)
    (present : ∀ a, base ≤ a → a < base + n →
      (space.readByte? e.before.external.backing .read a).isSome) :
    ∀ i : Fin n, readable e.after space (BitVec.ofNat 64 (base + i.val)) := by
  intro i
  have hi := i.isLt
  have bound : base+i.val < 2^32 := by omega
  have sz : base+i.val < 2^64 := Nat.lt_trans bound (by decide)
  simp only [readable, BitVec.toNat_ofNat, Nat.mod_eq_of_lt sz, read_present space e.before.external.backing e.after.external.backing]
  exact ⟨bound, present (base+i.val) (by omega) (by omega)⟩

end ProvableZdr.Gate.Proof.CallSetup
