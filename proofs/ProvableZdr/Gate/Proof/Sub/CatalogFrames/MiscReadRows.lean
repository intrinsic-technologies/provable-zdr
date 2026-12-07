import ProvableZdr.Gate.Proof.Sub.CatalogFrames.MiscReadTop
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.SnRows

/-! # The frames of `read` (0) and `readv` (19)

Both rows keep the files (`{ files := false }`): their walks keep every tty's output and keep the
files, the sealed pages and the absence of KVM objects (`MiscReadTop`). -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

theorem frame_0 :
    HandlerFrame 0 (fun raw => growingStacks (Files.Read.execute (Files.Read.Arguments.decode raw))) :=
  handlerFrame_of_sn rfl (fun _ => tty_growing (tk_read _)) (fun _ => sn_growing (sn_read _))

theorem frame_19 :
    HandlerFrame 19
      (fun raw => growingStacks (Files.Readv.execute (Files.Readv.Arguments.decode raw))) :=
  handlerFrame_of_sn rfl (fun _ => tty_growing (tk_readv _)) (fun _ => sn_growing (sn_readv _))

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
