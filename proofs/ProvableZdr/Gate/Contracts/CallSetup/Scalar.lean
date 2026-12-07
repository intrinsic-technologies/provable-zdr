import ProvableZdr.Gate.Contracts.CallSetup.Secret
import ProvableZdr.Gate.Contracts.CallSetup.Loaded
import ProvableZdr.Gate.Contracts.CallSetup.Processor
import ProvableZdr.Gate.Contracts.CallSetup.Regions

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Loader LinuxUserProofs X86 X86Proofs Crypto Prelude CallSetup

set_option maxRecDepth 8192

namespace CallSetup

private theorem scalar_push_addr {s : KernelState} (preSP : s.regValue .rsp = 0x4479d0) (i : Nat) (hi : i < 8) :
      (pushAddr s + BitVec.ofNat 64 i).toNat = 0x4479c8+i := by
    change (s.regValue .rsp - 8 + BitVec.ofNat 64 i).toNat = _
    rw [preSP]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    change (0x4479c8 + i % 2^64) % 2^64 = _
    omega

/-- The actual callee stack, descriptor and output addresses at the scalar site. -/
theorem scalar_frame {h e ret} (m : Control.MachineControl h e.before)
    (call : CryptoCall .p256 e ret) (pc : e.before.RIP = 0x401547) : SecretFrame e.after := by
  obtain ⟨_, _, ref, _, _⟩ := call.run
  have pid : e.before.external.task? pid1 = some ref.task := (Option.some_get ref.present).symm
  have vm : e.before.external.space? ref.task.space = some ref.space := (Option.some_get ref.spacePresent).symm
  have vm0 : e.before.external.space? ⟨0⟩ = some ref.space := (m.images.taskSpace ref.task pid) ▸ vm
  have push := secretPushFrame m call pc
  have selected := active call
  obtain ⟨sp, source⟩ := m.dispatcher.secretAt selected.1 selected.2 pc
  have preSP : e.before.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp sp
  have words {a v : Nat} (lo : 0x4479d0 ≤ a) (hi : a+8 ≤ 0x447bf9)
      (old : Control.frameWord e.before a v) : wordAt e.after a v := by
    apply push.bytes pid vm _ old
    intro j hj
    change j < (littleBytes 8 v).size at hj
    rw [littleBytes_size] at hj
    apply push.read
    intro i bound
    rw [selected_space ref, scalar_push_addr preSP i bound]
    exact image_separate m.images vm0 (gateBss (by omega) (by omega)) (gateBss (by omega) (by omega)) (by omega)
  have afterSP : reg e.after .rsp = 0x4479c8 := by
    have moved := call.stack
    change reg e.after .rsp + 8 = _ at moved
    change (e.before.regValue .rsp).toNat = 0x4479d0 at sp
    omega
  refine ⟨afterSP, (push.registers .rdi (by decide)).trans source.pointers, ?_,
    (push.registers .rdx (by decide)).trans source.lengths,
    (push.registers .rcx (by decide)).trans source.output, ?_, ?_, push.df.trans source.forward,
    words (by decide) (by decide) source.pointerWord,
    words (by decide) (by decide) source.lengthWord, words (by decide) (by decide) source.stackArg⟩
  · exact (push.registers .rsi (by decide)).trans (congrArg BitVec.toNat source.arity)
  · exact (push.registers .r8 (by decide)).trans (congrArg BitVec.toNat source.capacity)
  · exact (push.registers .r9 (by decide)).trans (congrArg BitVec.toNat source.arena)

theorem scalar_output_placement {h e ret} (m : Control.MachineControl h e.before)
    (call : CryptoCall .p256 e ret) (pc : e.before.RIP = 0x401547) :
    ∀ a, CryptoBridge.inRange (CryptoImage.p256.output e.after) a →
      CryptoBridge.inRange (0x408000, 0x14c728) a := by
  have frame := scalar_frame m call pc
  intro a member
  change reg e.after .rcx ≤ a ∧ a < reg e.after .rcx + reg e.after .r8 at member
  rw [frame.output, frame.capacity] at member
  change 0x408000 ≤ a ∧ a < 0x408000 + 0x14c728
  omega

end CallSetup

namespace GateContract

theorem callSetup_secretKeyFromBytes : Setup secretOp := by
  intro h e ret w _ inv site call ip
  have pc : e.before.RIP = 0x401547 := BitVec.toNat_inj.mp (by simpa [secretOp] using site)
  have m := inv.endpoint.refined.machine
  obtain ⟨_, _, ref, _, _⟩ := call.run
  have pid : e.before.external.task? pid1 = some ref.task := (Option.some_get ref.present).symm
  have vm : e.before.external.space? ref.task.space = some ref.space := (Option.some_get ref.spacePresent).symm
  have vm0 : e.before.external.space? ⟨0⟩ = some ref.space := (m.images.taskSpace ref.task pid) ▸ vm
  have push := secretPushFrame m call pc
  have pid' : e.after.external.task? pid1 = some ref.task := by rw [push.tables]; exact pid
  have vm' : e.after.external.space? ref.task.space = some ref.space := by rw [push.tables]; exact vm
  have frame := scalar_frame m call pc
  have preSP : e.before.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp
    (m.dispatcher.secretAt (active call).1 (active call).2 pc).1
  have stack (a n : Nat) (lo : 0x447798 ≤ a) (hi : a+n ≤ 0x447bf9) :
      ∀ i : Fin n, readable e.after ref.space (BitVec.ofNat 64 (a+i.val)) := by
    apply readable_range (e := e) (by omega)
    intro addr l u
    have rd := m.images.gateBssReadable pid (addr := addr) (by omega) (by omega)
    have user : AddressSpace.isUserAddress addr = true := decide_eq_true (show addr < 2^47-4096 by omega)
    simpa [Control.gateByte, pid, vm, user] using rd
  have stats (a n : Nat) (lo : 0x300000 ≤ a) (hi : a+n ≤ 0x300028) :
      ∀ i : Fin n, readable e.after ref.space (BitVec.ofNat 64 (a+i.val)) := by
    apply readable_range (e := e) (by omega)
    intro addr l u
    let seg : LoadSegment := ⟨6,0,0x300000,0,0x11000,4096⟩
    have member : seg ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have rd := segment_present m.images vm0 member (by decide +kernel) (off := addr-0x300000) (by change _ < 0x11000; omega)
    have eq : seg.vaddr + (addr-0x300000) = addr := by change 0x300000 + _ = _; omega
    exact eq ▸ rd
  obtain ⟨seed,size,bytes⟩ := observed_bytes pid' vm' 0x4479f0 32 (by decide) (fun i => by
    have rd := (stack 0x4479f0 32 (by decide) (by decide) i).2
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 0x4479f0 + i.val < 2^64 by have := i.isLt; omega)]
      using rd)
  refine ⟨trivial, ⟨seed, secret_observed frame size bytes⟩, ?_⟩
  intro args obs
  let r := entryState e.after (snapshot ref.space e.after.external.backing)
  have df : r.RFLAGS.DF = e.after.RFLAGS.DF := (entry_direction _ _).trans frame.forward.symm
  have pages := reserved_pages m call ref
  let view := entryView (r := r) pid' vm' rfl rfl rfl df pages
  have ready : MachineReady r := machineReady _ _ (snapshot_tables rfl (entry_cr3 _ _))
  have image := immutable_snapshot push m.images vm0 (selected_space ref) (by
    intro i hi
    rw [CallSetup.scalar_push_addr preSP _ hi]
    exact ⟨gateBss (by omega) (by omega), by omega, by omega⟩)
  refine ⟨r, view, ready, secret_valid call ip view frame ready (p256_loaded (r := r) image) stack stats obs, ?_⟩
  apply footprint call pid' vm' rfl rfl rfl df pages (by rw [frame.sp]; decide) (scalar_output_placement m call pc)
  change ∀ i : Fin (reg e.after .r8), readable e.after ref.space (BitVec.ofNat 64 (reg e.after .rcx + i.val))
  rw [frame.output, frame.capacity]
  exact stack _ _ (by decide) (by decide)

end GateContract
end ProvableZdr.Gate.Proof
