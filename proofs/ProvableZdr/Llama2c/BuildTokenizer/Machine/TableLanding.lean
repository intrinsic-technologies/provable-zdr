import ProvableZdr.Llama2c.BuildTokenizer.Machine.FrontReentry
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableReturn
import ProvableZdr.Llama2c.BuildTokenizer.BuildMainMalloc
import ProvableZdr.Mallocng.ScratchDepth.Interior.PhysicalFacts

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete Mallocng ScratchDepth.Interior Img Build

private theorem tableLive (a : Allocation) (site : a = .table ∨ a = .scores) :
    ∀ i ∈ ([4,5,22,53] : List Nat), (i,i) ∈ entryMap (Fn.build_tokenizer.live (a.label+1)) := by
  rcases site with rfl | rfl <;> decide +kernel

set_option maxRecDepth 16000 in
/-- The builder resumes with its physical stack, object pointer, FS base and
    direction flag at either table malloc's first RET. -/
theorem tableLanding (a : Allocation) (site : a = .table ∨ a = .scores) {y tid stack caller outer S}
    {o : CFG.Output Value KernelData Reg.count}
    (ag : Agrees instrs.lifting y)
    (run : Running y tid (block (a.label+1) a.afterBody o.values o.store stack))
    (args : AtScores caller outer o.values 0x418078) (root : caller.rsp=S+8+968) :
    reg y.machine .rsp=S-72 ∧ reg y.machine .rbp=S+8+368 ∧
    word (argsOf (Machine.ThreadContext.capture y.machine)) 53=0x418078 ∧
    (argsOf (Machine.ThreadContext.capture y.machine))[22].get 1=0 ∧ Reentry y.machine := by
  have rel := running_relation ag run
  have live (i : Nat) (member : i ∈ ([4,5,22,53] : List Nat)) :
      (i,i) ∈ instrs.knows (block (a.label+1) a.afterBody o.values o.store stack) := by
    rcases site with rfl | rfl
    · change (i,i) ∈ entryMap (Fn.build_tokenizer.live 1)
      exact tableLive .table (.inl rfl) i member
    · change (i,i) ∈ entryMap (Fn.build_tokenizer.live 2)
      exact tableLive .scores (.inr rfl) i member
  have val (i : Nat) (hi : i<Reg.count) (member : i∈([4,5,22,53] : List Nat)) :
      (argsOf (Machine.ThreadContext.capture y.machine))[i]=o.values[i] := by
    rw [argsOf_get,Reg.ofContext_capture]
    exact (rel.boundary.at_knows i i (live i member)).2.symm
  have get (i : Nat) (hi : i < Reg.count) (mem : i ∈ ([4,5,22,53] : List Nat)) :
      word (argsOf (Machine.ThreadContext.capture y.machine)) i hi = word o.values i hi :=
    congrArg (Value.get 64) (val i hi mem)
  have sp : reg y.machine .rsp = word o.values 4 := (argsOf_get64 _ 4 (by decide)).symm.trans (get 4 (by decide) (by decide))
  have bp : reg y.machine .rbp = word o.values 5 := (argsOf_get64 _ 5 (by decide)).symm.trans (get 5 (by decide) (by decide))
  refine ⟨?_,?_,(get 53 (by decide) (by decide)).trans args.fs,
    (congrArg (Value.get 1) (val 22 (by decide) (by decide))).trans args.df,?_⟩
  · rw [sp,args.stack,root]; bv_omega
  · rw [bp,args.object,root]; bv_omega
  · obtain ⟨e,found,rip⟩ := rel.boundary.rip
    change image.entry "build_tokenizer" = some e at found
    have linked : image.entry "build_tokenizer" = some ⟨Fn.build_tokenizer.fn,place_build_tokenizer⟩ := rfl
    cases Option.some.inj (found.symm.trans linked)
    rcases site with rfl | rfl
    · exact FrontPC.vocabBack.reentry ag run rip
    · exact FrontPC.scoresBack.reentry ag run rip

end ProvableZdr.Llama2c.BuildTokenizer.Machine
