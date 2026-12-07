import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.Space
import LinuxUserProofs.VM.FileWriteLaunch
import LinuxUserProofs.VM.Launch
import ProvableZdr.Gate.TraceProofs.MappedInode

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs

/-- The complete checkpoint page table and byte length survive every live
solo prefix, since its filesystem is the one supplied at launch. -/
theorem checkpointExtent {gate b req weights run loaded past solo}
    (launch : runqLaunch gate b req weights run loaded)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts)
    (hist : AdmittedEdges loaded past solo) (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none) :
    ∃ pages, solo.external.fileSystem.contents.get? soloPorts.model = some (.known Llama2c.ckptLen pages) ∧
      ∀ i < BackingStore.pageCount Llama2c.ckptLen, (pages.get? i).isSome = true := by
  let body := weights.toList.drop Llama2c.hdrLen
  have hdr : Llama2c.header.length = Llama2c.hdrLen := by decide +kernel
  have len : (Llama2c.ckptBytes body).length = Llama2c.ckptLen := by
    rw [Llama2c.ckptBytes,List.length_append,hdr,show body.length = Llama2c.bodyLen from launch.2.1.bodyOk]
    rfl
  obtain ⟨md,pages,_,_,_,rest⟩ :=
    launch.2.1.files.regular soloPorts.model (Llama2c.ckptBytes body) (.inl ⟨rfl,rfl⟩)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,row,dense,_⟩ := rest
  have atSolo := (extend_solo_prefix hist live []).1
  simp only [List.append_nil,Ladder.trace] at atSolo
  have kept := (ProvableZdr.Gate.LinuxLemmas.prefix_state safe (past.map Edge.decision)).files.1
  rw [atSolo] at kept
  rw [len] at row dense
  exact ⟨pages,by simpa only [kept] using row,dense⟩

end ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
