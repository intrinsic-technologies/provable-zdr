import ProvableZdr.Llama2c.MapWeights.OrdinaryRank
import ProvableZdr.Llama2c.MapWeights.ChainReturn

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Img Img.Fn.memory_map_weights

/-- Rank the final mapper epilogue from its actual native return witness.
    The endpoint receives the post on the store after all interleaved expiries. -/
theorem AtEpilogue.returnRank {l R stop p g C ud cd J v m caller b q x}
    (last : AtEpilogue p g C ud cd J v m) (saved : p.outer.ret = 0x4020d8)
    (frame : RankFrame l R)
    (finish : ∀ o {z y}, FinalAt p (g++[cd]) (fun k =>
        ((C k ∧ Holds (word p.outer.args 7+80) 64 ud.ptr k) ∧ Descriptors k p.map cd.ptr .classifier 1) ∧
        Holds (word p.outer.args 7+96) 64 cd.ptr k) o J →
      (Ladder.trace Spec.P l.initial z).ending = .exhausted → atPrefix l z = y.machine →
      R z y → Agrees instrs.lifting y → Running y l.tid (readerBack o.values o.store caller) →
      OnlyTask y.machine l.tid → MapperRank l stop y.machine b)
    (point : RankCursor l R (block 32 (b32 π) v m (Llama2c.ReadCheckpoint.frames 22 0x4020d8 caller)) q x) :
    MapperRank l stop x.machine (b+10) := by
  obtain ⟨o,done_,post⟩ := last
  let s := Llama2c.ReadCheckpoint.frames 22 0x4020d8 caller
  have tag := post.abi.1.trans (congrArg (fun pc : BitVec 64 => some (⟨64,pc⟩ : Value)) saved)
  have go : (block 32 (b32 π) v m s).blockStep image = .next (readerBack o.values o.store caller) :=
    ((Thread.blockStep_eq_done done_).2 s).trans
      (Llama2c.ReadCheckpoint.retTo (i:=22) (body:=Fn.read_checkpoint.b22 place_read_checkpoint) rfl tag)
  apply RankCursor.prependRank frame (MapperSteps.blockAt lookup go (by decide)) _ point
  intro z y reached
  obtain ⟨_,run,k,times,rfl⟩ := reached.running
  exact finish {o with store := k} (post.afterTimers times) reached.exhausted reached.state reached.held reached.agrees run reached.only

end ProvableZdr.Llama2c.MapWeights
