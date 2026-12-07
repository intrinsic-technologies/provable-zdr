import ProvableZdr.Gate.Contracts.CallSetup.Environment
import ProvableZdr.Gate.Contracts.CallSetup.Processor
import ProvableZdr.Gate.Proof.Crypto.Slices

namespace ProvableZdr.Gate.Proof.CallSetup
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
open Spec Spec.Gate Crypto LinuxUser LinuxUser.Loader LinuxUserProofs X86 Prelude

/-- The scalar, point, and key-schedule wrappers use the ordinary dispatcher
stack. Both linked images and every gate BSS byte inhabit the same RAM witness. -/
structure KeyEntry {e : Edge} {im : CryptoImage} {r : Machine.RamState} (v : EntryView e.after r) : Prop where
  ready : MachineReady r
  image : immutable r.external
  footprint : Footprint v im
  rsp : (r.regValue .rsp).toNat = 0x4479c8
  bss : ∀ p n, 0x408000 ≤ p → p+n ≤ 0x554728 → v.Covers ⟨p,n⟩
  statics : ∀ p n, 0x300000 ≤ p → p+n ≤ 0x300028 → v.Covers ⟨p,n⟩

theorem key_entry {h e im ret} (m : Control.MachineControl h e.before)
    (call : CryptoCall im e ret) (phase : e.before.RIP ≠ 0x40659f) (forward : e.before.RFLAGS.DF = 0)
    (lo : 0x408000 ≤ (im.output e.after).1)
    (hi : (im.output e.after).1 + (im.output e.after).2 ≤ 0x554728) :
    ∃ (r : Machine.RamState) (v : EntryView e.after r), KeyEntry (e := e) (im := im) v := by
  obtain ⟨_, _, ref, _, _⟩ := call.run
  have pid : e.before.external.task? pid1 = some ref.task := Option.get_mem ref.present
  have vm : e.before.external.space? ref.task.space = some ref.space := Option.get_mem ref.spacePresent
  have vm0 := (m.images.taskSpace ref.task pid) ▸ vm
  have pushed := call_push m call
  have pid' : e.after.external.task? pid1 = some ref.task := by rw [pushed.tables]; exact pid
  have vm' : e.after.external.space? ref.task.space = some ref.space := by rw [pushed.tables]; exact vm
  let r := entryState e.after (snapshot ref.space e.after.external.backing)
  have df : r.RFLAGS.DF = e.after.RFLAGS.DF := (entry_direction _ _).trans (pushed.df.trans forward).symm
  let v : EntryView e.after r := entryView (r := r) pid' vm' rfl rfl rfl df (reserved_pages m call ref)
  have sp : reg e.after .rsp = 0x4479c8 := by rw [(call_stack m call).2,if_neg phase]
  have placement : ∀ a, CryptoBridge.inRange (im.output e.after) a →
      CryptoBridge.inRange (0x408000,0x14c728) a := by
    intro a ⟨aLo,aHi⟩
    exact ⟨Nat.le_trans lo aLo,Nat.lt_of_lt_of_le aHi hi⟩
  have foot : Footprint v im := footprint (r := r) call pid' vm' rfl rfl rfl df (reserved_pages m call ref)
    (by rw [sp]; decide) placement (call_bss m ref lo hi)
  refine ⟨r,v,machineReady _ _ (snapshot_tables rfl (entry_cr3 _ _)),call_images m call ref,
    foot, (congrArg BitVec.toNat (v.registers .rsp)).trans sp, fun _ _ => call_bss m ref,?_⟩
  intro p n low high
  apply readable_range (e := e) (base := p) (n := n) (by omega)
  intro a lower upper
  let seg : LoadSegment := ⟨6,0,0x300000,0,0x11000,4096⟩
  have member : seg ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have eq : seg.vaddr + (a-0x300000) = a := by change 0x300000 + _ = _; omega
  exact eq ▸ segment_present m.images vm0 member (by decide +kernel)
    (off := a-0x300000) (by change _ < 0x11000; omega)

theorem KeyEntry.stack {e im r} {v : EntryView e.after r} (entry : KeyEntry (e := e) (im := im) v)
    {budget : Nat} (fits : budget ≤ 0x4479c8-0x408000) : Stack.Valid r budget := by
  unfold Stack.Valid Stack.region Stack.NoUnderflow Stack.returnSlot
  rw [entry.rsp]
  refine ⟨?_,v.allocated (entry.bss _ _ ?_ ?_),?_,by change 0x4479c8 % 16 = 8; decide⟩
  all_goals (try dsimp [Stack.returnAddressBytes, MemoryRegion.Bounded, userAddressLimit]); omega

theorem KeyEntry.returnWord {e im r ret} {v : EntryView e.after r} (entry : KeyEntry (e := e) (im := im) v)
    (call : CryptoCall im e ret) :
    (Stack.returnSlot r).Word64At r.external (BitVec.ofNat 64 ret) := by
  simpa only [Stack.returnSlot, Stack.returnAddressBytes, reg, v.registers] using
    v.word (return_word call) (by simpa only [Stack.returnSlot, Stack.returnAddressBytes, reg,
      v.registers] using entry.footprint.returnSlot)

end ProvableZdr.Gate.Proof.CallSetup
