import ProvableZdr.Llama2c.Musl.Stdio.FdopenInv

namespace ProvableZdr.Llama2c.Musl.Stdio.Fdopen
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

structure InvariantContext extends Context where
  session : Session
  files : List OpenFileSlot
  prior : Before toContext files
  phase : InputPhase

def invariantSpec (tid : Tid) : CallsSpec where
  Ctx := InvariantContext
  pre a v m := (spec tid).pre a.toContext v m ∧ Persistent a.prior ∧ a.kind.target a.session.pty a.session.ckpt a.session.tok=.file a.inode ∧
    StdioInv a.session (FileHeap.owns a.H) a.files a.phase a.caller.mem
  post a o rs := Outcome a.toContext o tid rs ∧ ∃ H', EndAt a.toContext o H' ∧
    StdioInv a.session (FileHeap.owns H') (newFiles a.toContext o a.files) a.phase o.store

theorem invariantBudget {tid limit n} (malloc : CallsBudgetAt image "malloc" (allocator tid) limit n) :
    CallsBudgetAt image "__fdopen" (invariantSpec tid) limit (n+328) := by
  intro a v m bound pre s
  obtain ⟨hp,g,target,inv⟩ := pre
  have ready := hp.2.1
  obtain ⟨t,ent,game⟩ := budget malloc a.toContext v m bound hp s
  refine ⟨t,ent,?_⟩
  intro K L id cur only α obs base
  apply Calls.mapEnd (game K L id cur only α obs base)
  rintro events u (⟨F,o,rs,fun_,last,stk,out,post,log⟩ | ⟨_,_,no,_⟩)
  · exact CallsEnd.of_returnThread ⟨F,fun_,last,stk,out⟩ ⟨post,post.preserve (fun _ _ => ⟨_,ready.start⟩) ready.codeEq ready.regular g target inv⟩ log
  · exact no.elim

theorem invariantContract {tid} (malloc : SatisfiesCalls image "malloc" (allocator tid)) :
    SatisfiesCalls image "__fdopen" (invariantSpec tid) := by
  intro limit
  obtain ⟨n,run⟩ := malloc limit
  exact ⟨n+328,invariantBudget run⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fdopen
