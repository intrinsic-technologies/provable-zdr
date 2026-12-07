import ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRowsDesc
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRowsMmap
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRowsOpen
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRowsExit

/-! # Parent-page isolation across child replies

The two handlers that can replace the image or retire a thread supply their page rows from
the shared exec read proofs. The finite census covers both the pre-exec child and the
engine. The exit-stage proof covers subsequent cleanup, release and notification replies. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRows

/-- Assemble the handler rows and the exit stages into the single-step invariant. -/
theorem childReplyIsolation_of_exec_exitGroup (exec : RowIso [59]) (exitGroup : RowIso [231]) :
    Sub.PhaseWindows.ChildReplyIsolation := by
  have core : RowIso _ := RowIso.append (RowIso.append ioRows openRow) descriptorRows
  have mem : RowIso _ := RowIso.append (RowIso.append taskRows mmapRow) mappingRows
  have rest : RowIso _ := RowIso.append (RowIso.append prlimitRow exec) exitGroup
  intro h s w answers u es inv
  refine childReplyIsolation_of (RowIso.mono (RowIso.append (RowIso.append core mem) rest) ?_) exitIso inv
  change childNumbers ⊆ _
  decide

end ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRows
