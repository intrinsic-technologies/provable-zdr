import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FrameBoundary
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ParentReads
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ArmReadFiles
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc

/-! The frame boundary at the record back edge, using the descriptor present at each
earlier marker or output read. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser CallSetup
open Sub.Kept Sub.Pid1FdSources

/-- A source history supplies the two reader words at the exact loads used by its read edges. -/
theorem frameBoundaryAtBack_of_source
    (bss : BssFdStepSrc) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x401146) :
    (monAt installed h).session.pending = .empty := by
  have files : FrameBoundary.ArmReadFilesOn h := by
    intro pre e tail cut v c f source parts past call who nr got site
    have prior := src_prefix src cut
    apply Sub.HandlerWalks.armReadFiles_of_prefixLookups ?_ ?_ source parts past call who nr got site
    · intro h0 x rest w0 split before on atLoad
      exact markerReader_at_load_of_history bss before (src_prefix prior split) on atLoad
    · intro h0 x rest w0 split before on atLoad
      exact outputReader_at_load_of_history bss before (src_prefix prior split) on atLoad
  exact FrameBoundary.frameBoundary_of_prefixFiles (fun cut => files cut) inv (Sub.Kept.parts_of_src src)
    (fun cut => ⟨Sub.Kept.parts_of_src (src_prefix src cut), (src_prefix src cut).extra.session⟩) sel pc

end ProvableZdr.Gate.Proof.Pid1Entries
