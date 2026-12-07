import ProvableZdr.Llama2c.Parts.Checkpoint.FopenExitSites.Terminal
import ProvableZdr.Llama2c.Parts.Checkpoint.RawExitSites.Entry
import ProvableZdr.Llama2c.Pipe.Device

namespace ProvableZdr.Llama2c.Parts.Checkpoint.FopenExitSites

open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Concrete CallLegs Musl.Stdio Llama2c.ReadCheckpoint CheckpointSiteStages CheckpointReadObligations

theorem fopenCovered : Covered (diagnostic 25) := by
  rintro l ds ⟨ds0,H0,ph,v,k,body,x,edge,pin,rsp,fs,df⟩ _
  cases edge with
  | fopen path kept =>
    have hk : k = x.machine.external := by
      obtain ⟨task, hit, phase⟩ := pin.running.user
      exact ((pin.agrees.tasks l.tid _ pin.running.position).user hit phase).2.2.2.2.2
    subst hk
    have slotEq : word v 4 - 8 = readerSp l ds0 - 96 := by rw [rsp]; bv_omega
    have hn := RawExitSites.slotToNat pin.frame.statics
    have win := pin.frame.cut0.extra.locals.heap.window
    have spEq : readerSp l ds0 = (readerSp l ds0 + 24 + 968) - 992 := by bv_omega
    have pos : (readerSp l ds0).toNat = (readerSp l ds0 + 24 + 968).toNat - 992 := by
      conv => lhs; rw [spEq]
      exact win.at_ (k:=992) (by decide)
    have above : (readerSp l ds0 + 24 + 968).toNat ≤ (reg (atPrefix l ds0) .rdi).toNat :=
      pin.frame.cut0.extra.modelPath.2.2.2.2.1
    have entry : DiagnosticEntry l 25 (Fn.read_checkpoint.b25 place_read_checkpoint) v x.machine := by
      refine .b25 (RawExitSites.diagnosticCommon pin.frame rsp fs)
        (RawExitSites.diagnosticMessage pin.frame rsp df pin.frame.files (by decide)) ?_ pin.frame.statics.rodata ?_ ?_ ?_
      · rw [slotEq,hn]; have := pin.frame.statics.align; have := pin.frame.statics.floor; omega
      · rw [slotEq,hn,path]; have := pin.frame.statics.floor; omega
      · rw [path]; exact kept.1
      · rw [path]; exact kept.2.2.1
    have game := terminal (Pipe.device l) entry pin.reads pin.tidWord
      (by simp [pin.frame.statics.noOutput.sink]) pin.agrees pin.running pin.only
      pin.frame.physical.1 pin.frame.physical.2 pin.frame.kernel
    intro tail live
    exact .inl ((pin.frame.at_.symm ▸ game.path.sites : Llama2c.Main.Exit.SiteTrace l (atPrefix l ds)).factAfter live)

end ProvableZdr.Llama2c.Parts.Checkpoint.FopenExitSites

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open Llama2c.ReadCheckpoint.CheckpointSiteStages

/-- Cover the formatted pathname diagnostic and its status-one exit. -/
theorem checkpointFopenExitSites : Covered (diagnostic 25) := FopenExitSites.fopenCovered

end ProvableZdr.Llama2c.Parts.Checkpoint
