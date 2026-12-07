import ProvableZdr.Gate.Proof.Sub.CatalogFrames.IoOpen
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.IoWrite
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.IoctlFrame
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.KeptFork
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.KeptPrlimit
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.KeptProc
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.KeptRegionRows
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.KeptSlow
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.KeptWait
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.KillFrame
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.MiscExec
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.MiscReadRows
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.SnRows
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.SockConnect
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.TtyStages
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.MmapFrame

/-! # `CatalogHandlerFrames`: the 30 census handlers

Each call of the reply census (`gateReplyNumbers`, the numbers `permittedCall` admits) keeps its
handler frame. The rows are the `frame_N` of this directory; row 34 is `handlerFrame_pause` and
row 9 (`mmap`) is `Quiet.Handlers.frame_9` (`MmapFrame`). Each row is
found by looking its own number up in the catalog. LinuxUser's 85 other catalog entries have no
row: no permitted edge runs them, and nothing here walks the catalog list. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet

/-- One census row: the catalog entry of `k` is `g`, and `g` keeps the frame. -/
private theorem row {number : BitVec 64} {handler g : Handler} (k : BitVec 64)
    (frame : HandlerFrame k.toNat g) (entry : catalog.lookup k = some g)
    (same : number.toNat = k.toNat) (found : catalog.lookup number = some handler) :
    HandlerFrame number.toNat handler := by
  obtain rfl : number = k := BitVec.eq_of_toNat_eq same
  obtain rfl := Option.some.inj (found.symm.trans entry)
  exact frame

set_option maxRecDepth 8000 in
theorem catalogHandlerFrames : CatalogHandlerFrames := by
  intro number handler mem found
  simp only [gateReplyNumbers, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h
  · exact row 0 frame_0 rfl h found
  · exact row 1 frame_1 rfl h found
  · exact row 2 frame_2 rfl h found
  · exact row 3 frame_3 rfl h found
  · exact row 8 frame_8 rfl h found
  · exact row 9 ProvableZdr.Gate.Proof.Quiet.Handlers.frame_9 rfl h found
  · exact row 10 frame_10 rfl h found
  · exact row 11 frame_11 rfl h found
  · exact row 12 frame_12 rfl h found
  · exact row 16 frame_16 rfl h found
  · exact row 19 frame_19 rfl h found
  · exact row 20 frame_20 rfl h found
  · exact row 33 frame_33 rfl h found
  · exact row 34 handlerFrame_pause rfl h found
  · exact row 41 frame_41 rfl h found
  · exact row 42 frame_42 rfl h found
  · exact row 57 frame_57 rfl h found
  · exact row 59 frame_59 rfl h found
  · exact row 61 frame_61 rfl h found
  · exact row 62 frame_62 rfl h found
  · exact row 117 frame_117 rfl h found
  · exact row 119 frame_119 rfl h found
  · exact row 158 frame_158 rfl h found
  · exact row 218 frame_218 rfl h found
  · exact row 228 frame_228 rfl h found
  · exact row 230 frame_230 rfl h found
  · exact row 231 frame_231 rfl h found
  · exact row 293 frame_293 rfl h found
  · exact row 302 frame_302 rfl h found
  · exact row 318 frame_318 rfl h found

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
