import ProvableZdr.Llama2c.Parts.Checkpoint.RawExitSites.Entry
import ProvableZdr.Llama2c.Parts.Checkpoint.RawExitSites.Literal
import ProvableZdr.Llama2c.Pipe.Device

namespace ProvableZdr.Llama2c.Parts.Checkpoint.RawExitSites

open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Concrete CallLegs Musl.Stdio Llama2c.ReadCheckpoint CheckpointSiteStages CheckpointReadObligations

private theorem literalSites {l ds0 H0 ph ds b body msg pc v k x}
    (site : CheckpointLiteral b body msg pc)
    (pin : AtThread l ds0 H0 ph ds x (block b body v k []))
    (rsp : word v 4 = readerSp l ds0 - 88) (fs : word v 53 = 0x418078) (df : v[22].get 1 = 0)
    (table : Llama2c.Main.Exit.ExitFileTable [] x.machine.external) :
    SitesFrom l .weights ds := by
  have literal : Readable x.machine.external msg 13 := by
    apply pin.frame.statics.rodata.access <;> cases site <;> decide
  have game := checkpointLiteralExit site (Pipe.device l) pin.reads pin.tidWord
    (by simp [pin.frame.statics.noOutput.sink]) (diagnosticCommon pin.frame rsp fs)
    (diagnosticMessage pin.frame rsp df table (by decide)) literal pin.agrees pin.running pin.only
    pin.frame.physical.1 pin.frame.physical.2 pin.frame.kernel
  intro tail live
  exact .inl ((pin.frame.at_.symm ▸ game.path.sites : Llama2c.Main.Exit.SiteTrace l (atPrefix l ds)).factAfter live)

theorem mmapCovered : Covered (diagnostic 27) := by
  rintro l ds ⟨ds0,H0,ph,v,k,body,x,edge,pin,rsp,fs,df⟩ _
  cases edge
  obtain ⟨_,_,_,_,table,_⟩ := pin.frame.files
  exact literalSites .mmap pin rsp fs df table

theorem reopenCovered : Covered (diagnostic 29) := by
  rintro l ds ⟨ds0,H0,ph,v,k,body,x,edge,pin,rsp,fs,df⟩ _
  cases edge
  obtain ⟨_,_,_,_,table,_⟩ := pin.frame.files
  exact literalSites .reopen pin rsp fs df table

end ProvableZdr.Llama2c.Parts.Checkpoint.RawExitSites

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open Llama2c.ReadCheckpoint.CheckpointSiteStages

/-- Cover the mmap and raw-open fwrite diagnostics and their status-one exits. -/
theorem checkpointRawExitSites : Covered (Either (diagnostic 27) (diagnostic 29)) :=
  RawExitSites.mmapCovered.either RawExitSites.reopenCovered

end ProvableZdr.Llama2c.Parts.Checkpoint
