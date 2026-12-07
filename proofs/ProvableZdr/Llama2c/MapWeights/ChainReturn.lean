import ProvableZdr.Llama2c.ReadCheckpoint.Blocks
import ProvableZdr.Llama2c.MapWeights.ChainSite

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng ScratchDepth.Interior Img Img.Fn.memory_map_weights

noncomputable abbrev readerBack (v : Regs) (k : KernelData) (s : Frames) :=
  Llama2c.ReadCheckpoint.block 22 (Fn.read_checkpoint.b22 place_read_checkpoint) v k s

/-- The row owner rebuilds the cut at the physical read_checkpoint successor
    of the mapper RET. Its heap and all ten charges use that same prefix. -/
def MapperReturned {l row} (p : Plan) (F : CallerFrame l instrs (RowStop l .weights row))
    (ds : List Decision) (s : Frames) (budget : Nat) (g : List Grant) (C : KernelData → Prop) : Prop :=
  ∀ {q x o J}, (Ladder.trace P l.initial q).ending = .exhausted → atPrefix l q = x.machine →
    F.holds x → Agrees instrs.lifting x → Running x l.tid (readerBack o.values o.store s) →
    OnlyTask x.machine l.tid → FinalAt p g C o J → HeapAt l q J →
    MapperPops l ds q (g.map (fun e => e.alloc.bytes)) → heapCallsClosed l q →
    IndexedToCut l .weightsBack (RowStop l .weights row) q x.machine budget

theorem ChainFrame.epilogue {l row p ds reserve} {F : CallerFrame l instrs (RowStop l .weights row)}
    {g C ud cd J v m caller budget} (frame : ChainFrame p ds F reserve) (room : reserve ≤ budget)
    (saved : p.outer.ret = 0x4020d8) (last : AtEpilogue p g C ud cd J v m)
    (finish : MapperReturned p F ds caller budget (g++[cd]) (fun k =>
      ((C k ∧ Holds (word p.outer.args 7+80) 64 ud.ptr k) ∧ Descriptors k p.map cd.ptr .classifier 1) ∧
        Holds (word p.outer.args 7+96) 64 cd.ptr k)) :
    ChainAt F ds ((g++[cd]).map (fun e => e.alloc.bytes)) J
      (block 32 (b32 π) v m (Llama2c.ReadCheckpoint.frames 22 0x4020d8 caller)) (budget+10) := by
  obtain ⟨o,done_,post⟩ := last
  let s := Llama2c.ReadCheckpoint.frames 22 0x4020d8 caller
  have tag := post.abi.1.trans (congrArg (fun pc : BitVec 64 => some (⟨64,pc⟩ : Value)) saved)
  have go : (block 32 (b32 π) v m s).blockStep image = .next (readerBack o.values o.store caller) :=
    ((Thread.blockStep_eq_done done_).2 s).trans
      (Llama2c.ReadCheckpoint.retTo (i:=22) (body:=Fn.read_checkpoint.b22 place_read_checkpoint) rfl tag)
  apply frame.span room (MapperSteps.blockAt lookup go (by decide))
  intro base q x point
  obtain ⟨_,run,k,times,rfl⟩ := point.running
  have actual : FinalAt p (g++[cd]) _ {o with store := k} J := post.afterTimers times
  have represented : (atPrefix l q).external = k :=
    (congrArg (fun z : KernelState => z.external) point.state).trans (running_relation point.agrees run).store.symm
  exact finish (o:={o with store := k}) point.exhausted point.state point.held point.agrees run point.only actual
    ⟨represented ▸ frame.env ▸ actual.live.heap.inv,base,point.history⟩ point.paid point.closed

end ProvableZdr.Llama2c.MapWeights
