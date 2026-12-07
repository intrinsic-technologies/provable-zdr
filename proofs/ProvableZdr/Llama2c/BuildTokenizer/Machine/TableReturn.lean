import ProvableZdr.Llama2c.BuildTokenizer.BuildMalloc
import ProvableZdr.Llama2c.MapWeights.InteriorSites

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs
open Img Build Mallocng

/-- Each of the tokenizer's public malloc calls returns to the linked block
    immediately following its CALL. -/
theorem allocReturnBlock (a : Allocation) {s o J depth req} {c : HeapCall}
    (post : HeapPost c o J depth req) (saved : c.call.ret = a.guard) :
    Thread.ret image (frames (a.label+1) a.guard s) o =
      .next (block (a.label+1) a.afterBody o.values o.store s) := by
  have tag := post.returns.1.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩ : Value)) saved)
  rw [frames,Thread.ret_call,tag,ite_eq_left (by simp [Frame.accepts]),Thread.enter_of_func lookup]
  cases a <;> rfl

set_option maxRecDepth 16000 in
/-- RAX and the restored stack pointer are live at all three linked returns.
    The physical word at the entry stack address identifies the same caller. -/
theorem allocReturnAt (a : Allocation) {l entry finish y s o J depth req} {c : HeapCall}
    (post : HeapPost c o J depth req) (saved : c.call.ret = a.guard)
    (sp : c.call.rsp = reg (atPrefix l entry) .rsp) (mem : c.call.mem = (atPrefix l entry).external)
    (atY : atPrefix l finish = y.machine) (ex : (Ladder.trace P l.initial finish).ending = .exhausted)
    (ag : Agrees instrs.lifting y) (running : Running y l.tid (block (a.label+1) a.afterBody o.values o.store s)) :
    AtPC l (atPrefix l finish) a.guard ∧ Llama2c.Main.BuildTokenizerSampler.poppedAt l entry finish ∧
      word o.values 0 = reg (atPrefix l finish) .rax ∧ o.store = (atPrefix l finish).external := by
  have back := ScratchDepth.Interior.running_relation ag running
  rw [←atY] at back
  obtain ⟨e,found,rip⟩ := back.boundary.rip
  change image.entry "build_tokenizer" = some e at found
  have linked : image.entry "build_tokenizer" = some ⟨Fn.build_tokenizer.fn,place_build_tokenizer⟩ := rfl
  cases Option.some.inj (found.symm.trans linked)
  have pc : AtPC l (atPrefix l finish) a.guard := by
    refine ⟨⟨_,ex,rfl⟩,atY ▸ running.current,atY ▸ running.user,?_⟩
    cases a <;> exact rip
  have live (j : Nat) (hj : j = 0 ∨ j = 4) :
      (j,j) ∈ instrs.knows (block (a.label+1) a.afterBody o.values o.store s) := by
    cases a with
    | table => change (j,j) ∈ entryMap (Fn.build_tokenizer.live 1); rcases hj with rfl|rfl <;> decide +kernel
    | scores => change (j,j) ∈ entryMap (Fn.build_tokenizer.live 2); rcases hj with rfl|rfl <;> decide +kernel
    | piece => change (j,j) ∈ entryMap (Fn.build_tokenizer.live 17); rcases hj with rfl|rfl <;> decide +kernel
  have rsp : word o.values 4 = reg (atPrefix l finish) .rsp :=
    congrArg (Value.get 64) (back.boundary.at_knows 4 4 (live 4 (.inr rfl))).2
  have ax : word o.values 0 = reg (atPrefix l finish) .rax :=
    congrArg (Value.get 64) (back.boundary.at_knows 0 0 (live 0 (.inl rfl))).2
  have stored : memLoad (atPrefix l entry).external (reg (atPrefix l entry) .rsp) 64 = a.guard := by
    rw [←mem,←sp]; exact saved
  exact ⟨pc,⟨rsp.symm.trans (post.returns.2.1.trans (congrArg (·+8) sp)),pc.rip.trans stored.symm⟩,ax,back.store⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine
