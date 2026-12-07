import ProvableZdr.Llama2c.ReadCheckpoint.Blocks
import ProvableZdr.Llama2c.MapWeights.EntryRegisters
import ProvableZdr.Llama2c.MapWeights.ClassifierSite

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Img

/-- The native epilogue and block 22's actual register map identify the
    physical back cut, including the caller's popped stack pointer. -/
theorem FinalAt.readerReturn {l q p g C o J stack x} (out : FinalAt p g C o J)
    (ex : (Ladder.trace P l.initial q).ending = .exhausted)
    (state : atPrefix l q = x.machine) (ag : Agrees instrs.lifting x)
    (run : Running x l.tid (Llama2c.ReadCheckpoint.block 22 (Fn.read_checkpoint.b22 place_read_checkpoint)
      o.values o.store stack)) :
    AtPC l (atPrefix l q) Cut.weightsBack.pc ∧
    reg (atPrefix l q) .rsp = p.outer.rsp+8 ∧ o.store = (atPrefix l q).external := by
  have rel := ScratchDepth.Interior.running_relation ag run
  obtain ⟨e,found,rip⟩ := rel.boundary.rip
  have linked : image.entry "read_checkpoint" = some ⟨Fn.read_checkpoint.fn,place_read_checkpoint⟩ := rfl
  change image.entry "read_checkpoint" = some e at found
  cases Option.some.inj (found.symm.trans linked)
  have sp := (rel.boundary.at_knows 4 4 (by
    change (4,4) ∈ entryMap (Fn.read_checkpoint.live 22)
    decide +kernel)).2
  have actual : word o.values 4 = reg x.machine .rsp := congrArg (Value.get 64) sp
  rw [state]
  exact ⟨⟨⟨q,ex,state⟩,run.current,run.user,rip⟩,actual.symm.trans out.abi.2.1,rel.store⟩

theorem FinalAt.readerControls {l : Launch} {p g C o J stack x} (out : FinalAt p g C o J)
    (r : Ready p) (ag : Agrees instrs.lifting x)
    (run : Running x l.tid (Llama2c.ReadCheckpoint.block 22 (Fn.read_checkpoint.b22 place_read_checkpoint)
      o.values o.store stack)) :
    word (argsOf (Machine.ThreadContext.capture x.machine)) 53 = p.tp ∧
    (argsOf (Machine.ThreadContext.capture x.machine))[22].get 1 = 0 := by
  have rel := ScratchDepth.Interior.running_relation ag run
  have fs := (rel.boundary.at_knows 53 53 (by
    change (53,53) ∈ entryMap (Fn.read_checkpoint.live 22); decide +kernel)).2
  have df := (rel.boundary.at_knows 22 22 (by
    change (22,22) ∈ entryMap (Fn.read_checkpoint.live 22); decide +kernel)).2
  have ctrl : savedControls o.values = savedControls p.outer.args := out.abi.2.2.2.2.2.2.2.2
  have tls : word o.values 53 = p.tp := (congrArg Prod.fst ctrl).trans r.tls
  simp only [word,argsOf_get]
  exact ⟨(congrArg (Value.get 64) fs).symm.trans tls,(congrArg (Value.get 1) df).symm.trans out.df⟩

theorem FinalAt.readerMxcsr {l : Launch} {p g C o J stack x} (out : FinalAt p g C o J)
    (r : Ready p) (ag : Agrees instrs.lifting x)
    (run : Running x l.tid (Llama2c.ReadCheckpoint.block 22 (Fn.read_checkpoint.b22 place_read_checkpoint)
      o.values o.store stack)) :
    MxcsrDefault x.machine := by
  have rel := ScratchDepth.Interior.running_relation ag run
  have mx := (rel.boundary.at_knows 39 39 (by
    change (39,39) ∈ entryMap (Fn.read_checkpoint.live 22); decide +kernel)).2
  have ctrl : savedControls o.values = savedControls p.outer.args := out.abi.2.2.2.2.2.2.2.2
  have eq39 : (argsOf (Machine.ThreadContext.capture x.machine))[39] = o.values[39] := by
    rw [argsOf_get, LinuxUserProofs.VM.Reg.ofContext_capture]
    exact mx.symm
  unfold MxcsrDefault
  rw [eq39]
  exact (congrArg Prod.snd ctrl).trans r.control

end ProvableZdr.Llama2c.MapWeights
