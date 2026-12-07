import ProvableZdr.Gate.Proof.Sub.CatalogFrames.IoctlTty
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.IoctlSnk

/-! # ioctl (row 16)

Footprint `{ files := false, pipes := false }`: the tty frame, and under the premises of
`HandlerEffect.tables` the files and no KVM object; the pipes are `pipes_16` (`PipesCatalog`).

- The files and the absence of KVM objects are walked under `SNk k u := NoKvm k → SealedFrame k u ∧
  NoKvm u`, a preorder. A descriptor whose description is a KVM driver file cannot exist in a
  kernel with no KVM object (`DescriptorContext.openFilePresent`, `NoKvm.files`), so the walk closes
  every KVM branch where its target is matched (`from_kvmDescriptor`); every other leaf is an `SN`
  leaf (`SNk.of_sn`).
- `TCSETS` sets the modes of the tty value it read at its start. Its update keeps the tty's
  output (`Tty.setTermios` changes the input and the modes), so the tty frame holds from the
  kernel the walk has reached and the tty read at the start (`from_tcsets`).

Both walks go by subroutine: `IoctlTty*` and `IoctlSnk*` walk each request family in its own
declaration and register it as an `hwalk_lemma`. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

theorem frame_16 : HandlerFrame 16
    (fun raw => growingStacks (Ioctl.execute (Ioctl.Arguments.decode raw))) := by
  intro raw _ _ _ ran
  refine ⟨fun _ => tty_growing (tk_ioctl _) ran, fun sealed free _ => ?_⟩
  have kept := (act_growingAt (fun _ _ _ _ _ _ hit => SNk.of_sn (SN.growAt _ _ _ _ _ _ hit))
    (snk_ioctl (Ioctl.Arguments.decode raw)) ran) free
  rw [show footprint 16 = { files := false, pipes := false } from rfl]
  exact ⟨fun _ => kept.1 sealed, fun _ => pipes_16 raw ran, fun o => absurd o (by decide),
    fun _ => kept.2⟩

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
