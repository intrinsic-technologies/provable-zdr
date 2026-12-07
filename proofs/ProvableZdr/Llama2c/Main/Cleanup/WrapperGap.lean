import ProvableZdr.Llama2c.Main.Cleanup.TransformerWeightsWalk

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs Mallocng Llama2c.RunState

/-- The physical decisions in a wrapper which never enters a public allocator. -/
def Gap (l : Launch) (start now : List Decision) := ∃ ds, now=start++ds ∧ OutsidePrefix l start ds

theorem Gap.advance {l from_ now x d y} (p : Gap l from_ now) (state : atPrefix l now=x.machine)
    (away : publicRequest x.machine x.machine.RIP=none)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x d=.next y []) : Gap l from_ (now++[d]) := by
  obtain ⟨ds,rfl,h⟩ := p
  exact ⟨ds++[d],List.append_assoc ..,(h.next (state.symm ▸ (step_next go).1) (state.symm ▸ away)).1⟩

/-- The linked return consumes the very CALL word supplied by the guard. -/
theorem actionPop {a : Free.Action} {o : Free.Out} (tag : o.tag=some (⟨64,a.pc⟩ : Value)) :
    Thread.ret Img.image (a.frames finalReturn.frames) o=
      .next (Free.Owner.transformer.block (a.label+2) o.values o.store finalReturn.frames) := by
  have valid : a.label+2<16 := by cases a <;> decide
  change Thread.ret Img.image (.call Free.Owner.transformer.symbol _ _::_) o=_
  rw [Thread.ret_call,tag,ite_eq_left (by simp [Frame.accepts]),Thread.enter_of_func Free.Owner.transformer.lookup,
    Free.Owner.transformer.present _ valid]; rfl

/-- Recover the next destructor block from the native post and the physical RET.
    The wrapper interval extends the receipt log without adding a heap entry. -/
theorem resumeWrapper {l row H before q z u i y rs J} {a : Free.Action} {o : Free.Out} {reserve}
    (cut : CutState l .freeTransformer row H) (at_ : At l .freeTransformer (atPrefix l row))
    (prior : ReleaseLedger l row before J) (history : Gap l before (q++[.run i]))
    (src : Calls.AllocatorReplies.PhysicalFacts l z.machine)
    (ag : Agrees Img.instrs.lifting z) (run : Running z l.tid u)
    (ret : ReturnThread Img.image (a.frames finalReturn.frames) o u)
    (pop : Thread.ret Img.image (a.frames finalReturn.frames) o=
      .next (Free.Owner.transformer.block (a.label+2) o.values o.store finalReturn.frames))
    (ex : (Ladder.trace P l.initial (q++[.run i])).ending=.exhausted) (state : atPrefix l (q++[.run i])=y.machine)
    (ag' : Agrees Img.instrs.lifting y)
    (run' : Running y l.tid (Free.Owner.transformer.block (a.label+2) o.values o.store finalReturn.frames))
    (only : OnlyTask y.machine l.tid)
    (held : (planAt l row H).holds (a.label+2) o.values o.store J rs)
    (survivor : AfterWeights l (atPrefix l row) (reg (atPrefix l row) .rsp+8) (mainCall (atPrefix l row)) H
      (a.label+2) o.values o.store J)
    (next : OuterSuffix l row H (a.label+2) reserve) : RowSuffix l .freeTransformer (atPrefix l row) reserve (q++[.run i]) y := by
  have same := thread_step_store (ret.step.trans pop)
  rw [(ScratchDepth.Interior.running_relation ag run).store,(ScratchDepth.Interior.running_relation ag' run').store] at same
  have mem : o.store=y.machine.external := (runningAt ag' run').1
  have files : Ladder.FileSystemUnchanged (atPrefix l row) y.machine := by
    change y.machine.external.fileSystem=_ ∧ _
    rw [←mem]; exact survivor.retained.files
  have safe : Safe l.initial y.machine l.tid l.ports := by
    apply BuildTokenizerSampler.safeBacking src.safe same
    intro p member off bound
    have initial := src.safe.files.1 ▸ member
    exact (files.2 _ (at_.2.2.files.1 ▸ initial) _ bound).trans
      ((at_.2.2.files.2 _ initial _ bound).trans (src.safe.files.2 _ initial _ bound).symm)
  have block := freshBlock ex state ag' run' safe (BuildTokenizerSampler.pipeFrameBacking src.pipe same) survivor.retained.kernel rfl
  have span : BlockPrefix l before (q++[.run i]) y :=
    ⟨history,block.state,block.memory,block.sockets,block.zombies,block.armed⟩
  exact next (prior.gap cut.closed span (mem ▸ survivor.retained.heap.inv)) block ag' run' only held

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
