import ProvableZdr.Gate.Contracts.CallSetup.Site

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser X86

/-- RSP in the dispatcher before and after each of the twenty measured CALLs.
REP's extra wrapper frame accounts for its separate stack cut. -/
theorem call_stack {e h im ret} (m : Control.MachineControl h e.before) (call : CryptoCall im e ret) :
    let caller := if e.before.RIP = 0x40659f then 0x4479b0 else 0x4479d0
    reg e.before .rsp = caller ∧ reg e.after .rsp = caller - 8 := by
  have selected := active call
  have found := Control.activeContext selected.1 selected.2
  have cuts : ∀ row ∈ ReleasePC.cryptoCalls, row.1 = 0x40659f ∨
      (0x4011b1 ≤ row.1 ∧ row.1 ≤ 0x4057e4) := by decide +kernel
  have source : reg e.before .rsp =
      (if e.before.RIP = 0x40659f then 0x4479b0 else 0x4479d0) := by
    split
    · next pc => exact (m.dispatcher.replySeal _ found pc).1
    · next other =>
      apply m.dispatcher.stack _ found
      left
      exact (cuts _ call.call).resolve_left fun eq => other (BitVec.toNat_inj.mp eq)
  refine ⟨source, ?_⟩
  have delta : reg e.after .rsp + 8 = reg e.before .rsp := call.stack
  rw [← source]
  omega

/-- Both AES seal continuations have room above the bottom of gate BSS and
use the phase caller's stack below the release's caller bound. -/
theorem seal_stack_bounds {h e ret} (m : Control.MachineControl h e.before) (call : CryptoCall .aesGcm e ret) :
    0x408000 ≤ reg e.after .rsp - AesGcm.Spec.Program.aes128gcmEncryptInPlace.minStackBytes ∧
      reg e.before .rsp ≤ 0x451040 := by
  have frames := call_stack m call
  change 0x408000 ≤ reg e.after .rsp - 2976 ∧ reg e.before .rsp ≤ 0x451040
  rw [frames.1, frames.2]
  split <;> decide

end ProvableZdr.Gate.Proof.CallSetup
