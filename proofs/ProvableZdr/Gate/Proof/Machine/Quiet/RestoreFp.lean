import LinuxUserProofs.Generated.FpFrame
import LinuxUser.Signal.Frame

namespace ProvableZdr.Gate.Proof.Quiet
open LinuxUser LinuxUser.Machine LinuxUserProofs.Generated X86 X86.Runtime X86.Machine
open X86.Machine.Bindings.PhysicalAccess X86.Machine.Bindings.MemoryType

set_option Elab.async false
#genpair_xframe LinuxUserProofs.Generated.XF
#genpair X86.Instructions.Operations.FXRSTOR

/-- A successful sigreturn restores architectural registers from memory. Its read of the
saved floating-point area preserves every field of the Linux kernel. -/
theorem restoreFp_external {p : Machine.Platform} {s u : KernelState} {addr}
    (restored : Signal.Frame.restoreFp p s addr = .ok u) : u.external = s.external := by
  unfold Signal.Frame.restoreFp at restored
  split at restored
  · cases restored
    rfl
  letI : X86.Machine.Bindings := p.bindings
  letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData := ⟨Machine.Platform.translate⟩
  let E := fun k : KernelData => k = s.external
  have hrd : ∀ {ε : Type} [MemoryType.Config] (a : BitVec 64),
      XFrame.SRel E Flags.none Flags.none
        (readPhysicalByte (exception := ε) a : SpecM ε (X86.State KernelData) UInt8) :=
    fun a => XFrame.readPhysicalByte_rel a
  have frame : XFrame.SRel E Flags.none Flags.none
      (X86.Instructions.Operations.FXRSTOR true s.DS addr 64) := by
    genpair_apply XF.X86.Instructions.Operations.FXRSTOR
    all_goals first | exact fun name c fuzz => XFrame.of_rel (unimplemented_rel name c fuzz) | genpair_hook
  have post := frame Flags.none s (Flags.none_le _) ⟨rfl, fun h => nomatch h⟩
  cases ran : (X86.Instructions.Operations.FXRSTOR true s.DS addr 64).run s with
  | mk value next =>
    rw [ran] at restored
    change X86.Instructions.Operations.FXRSTOR true s.DS addr 64 s = _ at ran
    rw [ran] at post
    cases value <;> cases restored
    exact post.1

#genpair_frame_off
end ProvableZdr.Gate.Proof.Quiet
