import ProvableZdr.Llama2c.Musl.Stdio.FcloseInv

namespace ProvableZdr.Llama2c.Musl.Stdio.Fclose
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

structure InvariantContext extends Context where
  session : Session
  before : List OpenFileSlot
  after_ : List OpenFileSlot
  position : Cut toContext before after_
  phase : InputPhase

def invariantSpec (tid : Tid) : CallsSpec where
  Ctx := InvariantContext
  pre a v m := (spec tid).pre a.toContext v m ∧ Persistent a.position ∧
    StdioInv a.session (FileHeap.owns a.H) a.before a.phase a.caller.mem
  post a o rs := Outcome a.toContext tid o rs ∧ ∃ H', FreeAt a.toContext tid o rs H' ∧ FreeView a.toContext o.store H' ∧
    StdioInv a.session (FileHeap.owns H') a.after_ a.phase o.store

theorem invariantBudget {tid limit n} (free : CallsBudgetAt image "free" (Mallocng.freeSpec (FileHeap.rule tid)) limit n) :
    CallsBudgetAt image "fclose" (invariantSpec tid) limit (n+135) := by
  intro a v m bound pre s
  obtain ⟨hp,g,inv⟩ := pre
  obtain ⟨t,ent,game⟩ := budget free a.toContext v m bound hp s
  refine ⟨t,ent,?_⟩
  intro K L id cur only α obs base
  apply Calls.mapEnd (game K L id cur only α obs base)
  rintro events u (⟨F,o,rs,fun_,last,stk,out,post,log⟩ | ⟨_,_,no,_⟩)
  · exact CallsEnd.of_returnThread ⟨F,fun_,last,stk,out⟩ ⟨post,Outcome.preserve post hp.2.2 g inv⟩ log
  · exact no.elim

/-- Public drained fclose returns the full stable invariant for the exact
remaining list and the allocator state after free(FILE). -/
theorem invariantContract {tid} (heap : Mallocng.HeapContracts image (FileHeap.rule tid)) :
    SatisfiesCalls image "fclose" (invariantSpec tid) := by
  intro limit
  obtain ⟨n,free⟩ := FileHeap.freePublic heap limit
  exact ⟨n+135,invariantBudget free⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fclose
