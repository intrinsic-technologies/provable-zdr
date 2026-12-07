import ProvableZdr.Gate.TraceProofs.CheckpointRoot
import ProvableZdr.Gate.Proof.Files.WeightsInjective
import ProvableZdr.Gate.LinuxLemmas.SpecSafety

/-! Connect the gate's last completed write to the physical page correspondence at a reached mmap. -/
namespace ProvableZdr.Gate.Proof.Frame
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection

private theorem file_byte_frame {size} {ps : VM.FilePageMap} {j s : BackingStore}
    (reads : ∀ p ∈ (FileContents.known size ps).pages, ∀ off < BackingStore.pageSize, j.read p off = s.read p off)
    (pos : Nat) : FileContents.byte ps j pos = FileContents.byte ps s pos := by
  cases row : ps[pos / BackingStore.pageSize]? with
  | none => rw [VM.fileByte_of_hole _ row,VM.fileByte_of_hole _ row]
  | some p =>
    rw [VM.fileByte_of_page _ row,VM.fileByte_of_page _ row]
    exact reads p (List.mem_map.mpr ⟨(_,p),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr row,rfl⟩)
      _ (Nat.mod_lt _ (by decide))

private theorem file_read_frame {size} {ps : VM.FilePageMap} {j s : BackingStore}
    (bytes : ∀ pos, FileContents.byte ps j pos = FileContents.byte ps s pos) :
    FileContents.read (.known size ps) j 0 size = FileContents.read (.known size ps) s 0 size := by
  simp only [FileContents.read,bytes]

private theorem writer_file {src dst : KernelState} {steps size ps}
    (path : CallSetup.DispatcherPath src steps dst) (quiet : ∀ e ∈ steps, UnchangedModel e)
    (row : src.external.fileSystem.contents.get? 7 = some (.known size ps)) :
    dst.external.fileSystem.contents.get? 7 = some (.known size ps) ∧
      ∀ pos, FileContents.byte ps src.external.backing pos = FileContents.byte ps dst.external.backing pos := by
  induction path with
  | nil => exact ⟨row,fun _ => rfl⟩
  | cons step allowed tail ih =>
    have same := quiet _ List.mem_cons_self
    have rest := ih (fun e mem => quiet e (List.mem_cons_of_mem _ mem)) (same.1.symm.trans row)
    exact ⟨rest.1,fun pos => (file_byte_frame (same.2 _ row) pos).trans (rest.2 pos)⟩

end ProvableZdr.Gate.Proof.Frame
