import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalOpenFrame
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLocalReader
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReaderGraph
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNativeLocal

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSplice
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Mallocng.ScratchDepth.Interior Img CheckpointNative Lean

private abbrev LocalEntry (e : Entry KernelData) := ∀ b body, e.func.blocks b = some body → ExpiryLocal code body
private theorem linkedLocal {f e actual} (found : image.entry f = some e)
    (inImage : image.entry f = some actual) (ok : LocalEntry actual) : LocalEntry e :=
  Option.some.inj (inImage.symm.trans found) ▸ ok

macro "checkpoint_route_local " found:ident sym:str ns:ident : tactic => do
  let fn := mkIdent (`ProvableZdr.Llama2c.Img.Fn ++ ns.getId ++ `fn)
  let placement := mkIdent (`ProvableZdr.Llama2c.Img ++ Name.mkSimple ("place_" ++ ns.getId.toString))
  let blocks := mkIdent (`ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative.Locality ++ ns.getId ++ `blocks)
  `(tactic| exact linkedLocal (actual := ⟨$fn,$placement⟩) $found
      (Image.ofList_entry (code := code) namesNodup
        (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl) $blocks)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
private theorem extraLocal {f e} (found : image.entry f = some e)
    (one : f ∈ ["__fdopen","fopen","read_checkpoint","__ofl_add","__strchrnul","strchr","strlen","memset"]) :
    LocalEntry e := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at one
  rcases one with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · checkpoint_route_local found "__fdopen" __fdopen
  · checkpoint_route_local found "fopen" fopen
  · checkpoint_route_local found "read_checkpoint" read_checkpoint
  · checkpoint_route_local found "__ofl_add" __ofl_add
  · checkpoint_route_local found "__strchrnul" __strchrnul
  · checkpoint_route_local found "strchr" strchr
  · checkpoint_route_local found "strlen" strlen
  · exact (allocatorRegistered "memset" (by decide)).locality e found

/-- Timer locality on the prefix after the FILE pop, including fdopen
    initialization and the reader instructions before a diagnostic. -/
theorem routeLocal {t root s} (boundary : ThreadAt instrs root t s)
    (member : readerRegion.block t.fn t.label = true) (active : frontier t.fn t.label = false) :
    ExpiryLocal code t.cursor.body := by
  by_cases lib : CheckpointLibraryPC.certificate.Member t.fn
  · exact localCursors boundary lib
  obtain ⟨e,found,⟨body,block⟩,is,_,pos,eqn,_⟩ := boundary
  have whole := extraLocal found (readerRegion_other member active lib) _ _ block
  rw [← ((instrs.fn t.fn e found).block _ _ block).block] at whole
  have tail := residual_local whole t.index
  rw [pos] at tail
  exact eqn.symm ▸ tail

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSplice
