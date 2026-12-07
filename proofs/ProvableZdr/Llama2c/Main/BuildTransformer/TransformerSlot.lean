import ProvableZdr.Llama2c.Main.BuildTransformer.TransformerEnter
import ProvableZdr.Llama2c.Main.BuildTransformer.Running
import ProvableZdr.Llama2c.Main.BuildTransformer.Prefix
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSlot

namespace ProvableZdr.Llama2c.Composition.TransformerEnter
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c Concrete Llama2c.Main

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

def readerIndices : List Nat := [1,2,3,4,6,7,8,9,12,13,14,22,39,53]

private theorem live (G : Image.Instrs engineMachine Img.image) (c : Call)
    (i : Nat) (member : i ∈ readerIndices) : (i,i) ∈ G.knows (after c) := by
  obtain ⟨e, registered, function⟩ := Image.func_eq_some Llama2c.ReadCheckpoint.lookup
  have zero : e.func.blocks 0 = some (Img.Fn.read_checkpoint.b0 Img.place_read_checkpoint) := by
    rw [function]
    rfl
  have map : G.knows (after c) = entryMap (Img.Fn.read_checkpoint.live 0) := by
    rw [G.knows_of (t := after c) registered]
    change (((G.fn "read_checkpoint" e registered).instrs 0).drop 0).2.map = _
    rw [InstrsOn.drop_zero]
    exact ((G.fn _ e registered).block 0 _ zero).entry.trans (by rw [function]; rfl)
  rw [map]
  simp only [readerIndices, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem readerGpr {G : Image.Instrs engineMachine Img.image} {x : State Img.image} {c : Call} {tid}
    (agree : Agrees G.lifting x) (run : Running x tid (after c))
    (i : Nat) (small : i < 16) (member : i ∈ readerIndices) :
    (ThreadContext.capture x.machine).GPR[i] = word (Calls.Transformer.readArgs c.args) i
      (by unfold Reg.count; omega) := by
  obtain ⟨_,eq⟩ := CallLegs.physicalGpr agree run small (live G c i member)
  exact (congrArg (fun a : Value => a.get 64) eq).symm

/-- Capture the live reader arguments, the two paths and all parsed FILE and
    heap facts at the checkpoint cut on the consumed launch prefix. -/
theorem checkpointSlot {l ds turns H s c} (src : ParsedSlot l ds H s) (files : StdioInv l s H)
    (effect : ReaderEntry s c) (mx : Musl.Fmt.MxDefault ((Calls.Transformer.readArgs c.args)[39].get 32))
    (span : CallLegs.OutsidePrefix l ds turns) (G : Image.Instrs engineMachine Img.image)
    {x : State Img.image} (agree : Agrees G.lifting x) (run : Running x l.tid (after c)) :
    Llama2c.ReadCheckpoint.CheckpointSlot l (ds ++ turns) H x.machine := by
  let v := Calls.Transformer.readArgs c.args
  have store : Calls.Transformer.pushed c = x.machine.external := (CallLegs.runningAt agree run).1
  have physical (i : Nat) (small : i < Reg.count) (member : i ∈ readerIndices) :
      v[i] = (argsOf (ThreadContext.capture x.machine))[i] :=
    (CallLegs.physicalReg agree run small (live G c i member)).choose_spec
  have gr := readerGpr agree run
  have rsp : reg x.machine .rsp = reg s .rsp - 24 := (gr 4 (by decide) (by decide)).trans effect.stack
  have base : reg x.machine .rsp + 24 = reg s .rsp := by rw [rsp]; bv_normalize
  have fs := (congrArg (fun a : Value => a.get 64) (physical 53 (by decide) (by decide)).symm).trans effect.fs
  have df := congrArg (fun a : Value => a.get 1) ((physical 22 (by decide) (by decide)).symm.trans effect.df)
  have kept : KeptBytes s.external x.machine.external (writes (reg s .rsp)) := store ▸ effect.stores
  have image := files.imageOfStaticWords kept.space (staticLoadKept (t := x.machine) src.toMainLocalsMem kept)
  have locals := localsKept src.toMainLocalsMem kept fs df
  have output := outputAndSettings src kept locals.pristine
  obtain ⟨model, tokenizer⟩ := readerPaths src effect
  have di : reg x.machine .rdi = word v 7 := gr 7 (by decide) (by decide)
  obtain ⟨backing, equal⟩ := kept.eq
  constructor
  · rwa [base]
  · rw [rsp, show reg x.machine .rbx = reg s .rsp + 80 from (gr 3 (by decide) (by decide)).trans effect.object]
    bv_normalize
  · exact (gr 12 (by decide) (by decide)).trans effect.steps
  · exact (gr 13 (by decide) (by decide)).trans effect.seed
  · exact (gr 14 (by decide) (by decide)).trans effect.options
  · rw [← physical 39 (by decide) (by decide)]
    exact mx
  · exact store ▸ groupAtReader src files effect
  · exact output.1
  · exact output.2
  · exact span.noHeapSinceLaunch src.noHeapSinceLaunch
  · exact image.1
  · exact image.2
  · exact src.singleSpace.kept kept
  · exact kept.space.trans src.space
  · rw [base, di, ← store]
    exact model
  · rw [base, ← store]
    exact tokenizer
  · rw [equal]
    exact src.freeFd
  · rw [kept.space]
    exact src.unmapped
  · exact src.inodesUnmapped.of_view kept.space (equal ▸ rfl)
  · rw [kept.space]
    exact src.modelUnmapped
  · rw [kept.space]
    exact src.zero

end ProvableZdr.Llama2c.Composition.TransformerEnter
