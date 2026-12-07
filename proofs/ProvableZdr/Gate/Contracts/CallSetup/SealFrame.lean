import ProvableZdr.Gate.Contracts.CallSetup.Environment

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Crypto

/-- Stack words at and above the caller's RSP survive the hardware return-address push.
This covers both the ordinary dispatcher and the REP wrapper's extra 32 bytes. -/
theorem call_word {h e im ret} (m : Control.MachineControl h e.before)
    (call : CryptoCall im e ret) {a n : Nat} (above : reg e.before .rsp ≤ a)
    (bound : a + 8 ≤ 0x554728) (old : Control.frameWord e.before a n) : wordAt e.after a n := by
  obtain ⟨_, _, ref, _, _⟩ := call.run
  have pid : e.before.external.task? pid1 = some ref.task := (Option.some_get ref.present).symm
  have vm : e.before.external.space? ref.task.space = some ref.space := (Option.some_get ref.spacePresent).symm
  have vm0 : e.before.external.space? ⟨0⟩ = some ref.space := (m.images.taskSpace ref.task pid) ▸ vm
  have pushed := call_push m call
  apply pushed.bytes pid vm _ old
  intro j hj
  change j < (littleBytes 8 n).size at hj
  rw [littleBytes_size] at hj
  apply pushed.read
  intro i hi
  rw [selected_space ref]
  have stack := (call_stack m call).1
  have lower : 0x4479b0 ≤ reg e.before .rsp := by rw [stack]; split <;> decide
  have upper : reg e.before .rsp ≤ 0x4479d0 := by rw [stack]; split <;> decide
  have addr : (pushAddr e.before + BitVec.ofNat 64 i).toNat = reg e.before .rsp - 8 + i := by
    change ((e.before.regValue .rsp - 8) + BitVec.ofNat 64 i).toNat = _
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    change ((2^64-8 + reg e.before .rsp) % 2^64 + i%2^64)%2^64 = _
    omega
  rw [addr]
  apply image_separate m.images vm0 (gateBss (by omega) (by omega))
    (gateBss (by omega) (by omega)) (by omega)

/-- At READY and REP the message length and stack-passed capacity agree in the
actual entry state, including REP's wrapper frame. -/
theorem seal_capacity {h e ret} (m : Control.MachineControl h e.before)
    (call : CryptoCall .aesGcm e ret) (site : e.before.RIP.toNat ∈ sealOp.sites) :
    wordAt e.after (reg e.after .rsp + 8) (reg e.after .r9 + 16) ∧
      reg e.after .r9 = (if e.before.RIP = 0x401319 then 5 else 13857) := by
  have cut := Control.activeContext (active call).1 (active call).2
  have sp := call_stack m call
  have same := (call_push m call).registers .r9 (by decide)
  have moved : reg e.after .rsp + 8 = reg e.before .rsp := call.stack
  have src : e.before.RIP.toNat = 0x401319 ∨ e.before.RIP.toNat = 0x40659f := by
    simpa [sealOp] using site
  rw [moved, same]
  rcases src with pc | pc
  · have ip : e.before.RIP = 0x401319 := BitVec.toNat_inj.mp pc
    obtain ⟨word, len⟩ := m.dispatcher.readySeal _ cut ip
    have rsp : reg e.before .rsp = 0x4479d0 := by rw [sp.1, ip]; decide
    have n : reg e.before .r9 = 5 := congrArg BitVec.toNat len
    rw [rsp, n, ip]
    exact ⟨call_word m call (a := 0x4479d0) (by omega) (by decide) word, rfl⟩
  · have ip : e.before.RIP = 0x40659f := BitVec.toNat_inj.mp pc
    obtain ⟨rsp, _, word, len, _⟩ := m.dispatcher.replySeal _ cut ip
    have sp0 : reg e.before .rsp = 0x4479b0 := rsp
    have n : reg e.before .r9 = 13857 := congrArg BitVec.toNat len
    rw [sp0, n, ip]
    exact ⟨call_word m call (a := 0x4479b0) (by omega) (by decide) word, rfl⟩

end ProvableZdr.Gate.Proof.CallSetup
