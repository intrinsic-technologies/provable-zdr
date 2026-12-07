import ProvableZdr.Llama2c.Parts.Checkpoint.FcloseSites.Entry
import ProvableZdr.Llama2c.Parts.Checkpoint.FcloseSites.Post

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open Llama2c.ReadCheckpoint.CheckpointSiteStages

/-- Store the length, close the FILE and return to b17.
    The `told` pin carries the FILE's mapped owner (`FileOwner p`) and the
    canonical `fclose` context (`B16CloseContext`, which gives
    `ReaderFcloseContext` for `checkpointFcloseObligations`). Main's sentinels
    (`layout`) cross `fclose` by `afterFcloseSentinels` with that owner;
    the path word (`pathAt`) by `afterFcloseExtra` with the pin's
    `ReaderPathApart`. -/
theorem checkpointCloseSites : LocalRules → Segment told closed := by
  rintro rules l ds ⟨x, t, ds0, H0, p, pages, out, rfl, atX, fo, _, _, owner, ctx, apart,
      history, slotEq, lay, path, parsed, src⟩ _
  exact FcloseSites.closeSuffix rules atX fo ctx owner apart history slotEq lay path
    (fun h₀ move post frame' extra' sent' ag' run' only' tail _ =>
      .inr ⟨[], tail, rfl, by
        rw [List.append_nil]
        exact ⟨_, _, FcloseSites.buildClosedEntry atX fo ctx history slotEq lay parsed src
          h₀ move post frame' extra' sent' ag' run' only'⟩⟩)

end ProvableZdr.Llama2c.Parts.Checkpoint
