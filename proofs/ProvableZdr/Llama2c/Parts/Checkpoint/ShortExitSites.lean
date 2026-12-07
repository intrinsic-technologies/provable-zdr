import ProvableZdr.Llama2c.Parts.Checkpoint.RawExitSites.Entry
import ProvableZdr.Llama2c.Parts.Checkpoint.RawExitSites.Exit

namespace ProvableZdr.Llama2c.Parts.Checkpoint.ShortExitSites

open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Concrete CallLegs Musl.Stdio Llama2c.Calls Llama2c.ReadCheckpoint CheckpointSiteStages CheckpointReadObligations
open Llama2c.Main.Exit Mallocng

/-- The exit stack, including the pushed return address, lies in the main
    frame's stack range excluded from heap allocations. -/
private theorem stackForeign {l ds0 H0 ph ds s v}
    (frame : ReaderFrame l ds0 H0 ph ds s) (rsp : word v 4 = readerSp l ds0 - 88) :
    FileHeap.Foreign (heapEnv l) ((word v 4 - 8) - BitVec.ofNat 64 1024) 1032 := by
  have slot : CheckpointSlot l ds0 H0 (atPrefix l ds0) := frame.cut0.extra
  let top := (readerSp l ds0 + 24) + 968
  have base : (word v 4 - 8) - BitVec.ofNat 64 1024 = top - BitVec.ofNat 64 2112 := by
    rw [rsp]; dsimp [top]; bv_omega
  rw [base]
  exact slot.locals.heap.window.foreignAt slot.locals.layout.stackForeign (by decide) (by decide)

theorem shortCovered : Covered (diagnostic 24) := by
  rintro l ds ⟨ds0,H0,ph,v,k,body,x,edge,pin,rsp,fs,_⟩ _
  cases edge with
  | @short fp H consumed =>
    have mem : k = x.machine.external := by
      obtain ⟨task,hit,phase⟩ := pin.running.user
      exact ((pin.agrees.tasks l.tid _ pin.running.position).user hit phase).2.2.2.2.2
    obtain ⟨_,_,_,heap,_,_,_,_,io,cin,cout,_⟩ := pin.frame.files
    obtain ⟨_,win,_⟩ := pin.frame.statics.window
    have tab := ExitFileTable.ofStdio io (.inr ⟨_,rfl⟩) cin cout (by
      intro f hf
      obtain rfl := List.mem_singleton.mp hf
      exact mem ▸ consumed) win.injective
    have own := (io.heapFiles ⟨fp,.checkpoint⟩ (by simp)).2.1
    have slot : CheckpointSlot l ds0 H0 (atPrefix l ds0) := pin.frame.cut0.extra
    have game := RawExitSites.exitWithLocalWords .shortRead pin.reads pin.tidWord
      (RawExitSites.diagnosticCommon pin.frame rsp fs) tab (by
        intro f hf z hz
        obtain rfl := List.mem_singleton.mp hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact StdioLayout.fileApart heap.inv own
            ⟨_,slot.locals.layout.dataSeg,by decide,by decide⟩
        · exact StdioLayout.fileApart heap.inv own
            ⟨_,slot.locals.layout.dataSeg,by decide,by decide⟩
        · exact StdioLayout.fileApart heap.inv own (stackForeign pin.frame rsp))
      pin.agrees pin.running (travelReadyOfKernel pin.frame.physical.1 pin.only pin.frame.kernel)
      pin.frame.physical.2
    intro tail live
    exact .inl ((pin.frame.at_.symm ▸ game.path.sites : SiteTrace l (atPrefix l ds)).factAfter live)

end ProvableZdr.Llama2c.Parts.Checkpoint.ShortExitSites

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open Llama2c.ReadCheckpoint.CheckpointSiteStages

/-- Cover the short-read exit with its single consumed FILE. -/
theorem checkpointShortExitSites : Covered (diagnostic 24) := ShortExitSites.shortCovered

end ProvableZdr.Llama2c.Parts.Checkpoint
