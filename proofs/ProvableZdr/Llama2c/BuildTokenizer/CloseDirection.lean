import ProvableZdr.Llama2c.Musl.Stdio.FcloseInvariantCall

namespace ProvableZdr.Llama2c.BuildTokenizer.CloseDirection
open Musl.Stdio Musl.Stdio.Fclose
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- Ordinary fclose postcondition together with the direction bit in its actual return registers. -/
def rawSpec (tid : Tid) : CallsSpec where
  Ctx := Fclose.Context
  pre := (Fclose.spec tid).pre
  post a o rs := Fclose.Outcome a tid o rs ∧ o.values[22].get 1=0

/-- Release fclose on the invariant context. The public post also carries
    the clear DF required by the caller that supplied its FILE to fclose. -/
def spec (tid : Tid) : CallsSpec true where
  Ctx := InvariantContext
  pre := (Fclose.invariantSpec tid).pre
  post a o rs := (Fclose.invariantSpec tid).post a o rs ∧ o.values[22].get 1=0

theorem budget {tid limit n} (free : CallsBudgetAt image "free" (Mallocng.freeSpec (FileHeap.rule tid)) limit n) :
    CallsBudgetAt image "fclose" (spec tid) limit (n+135) := by
  intro a v m bound pre s
  obtain ⟨t,ent,game⟩ := Fclose.invariantBudget free a v m bound pre s
  refine ⟨t,ent,?_⟩
  intro K L id cur only α obs base
  apply Calls.mapEnd (game K L id cur only α obs base)
  rintro events u (⟨F,o,rs,fun_,last,stk,out,post,log⟩ | ⟨_,_,no,_⟩)
  · exact CallsEnd.of_returnThread ⟨F,fun_,last,stk,out⟩ ⟨post,post.1.df⟩ log
  · exact no.elim

end ProvableZdr.Llama2c.BuildTokenizer.CloseDirection
