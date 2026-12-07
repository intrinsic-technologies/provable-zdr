import ProvableZdr.Llama2c.Musl.Stdio.FopenInv

namespace ProvableZdr.Llama2c.Musl.Stdio.Fopen
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

structure InvariantContext extends Context where
  streams : Session
  files : List OpenFileSlot
  prior : Before toContext files
  phase : InputPhase

def invariantSpec (tid : Tid) : CallsSpec where
  Ctx := InvariantContext
  pre a v m := (spec tid).pre a.toContext v m ∧ Persistent a.prior ∧ a.kind.target a.streams.pty a.streams.ckpt a.streams.tok=.file a.inode ∧
    StdioInv a.streams (FileHeap.owns a.H) a.files a.phase a.caller.mem
  post a o rs := (spec tid).post a.toContext o rs ∧ ∃ H', HeapAt a.toContext tid o rs H' ∧
    StdioInv a.streams (FileHeap.owns H') (filesAfter a.toContext o a.files) a.phase o.store

theorem invariantBudget {tid limit n} (malloc : CallsBudgetAt image "malloc" (Fdopen.allocator tid) limit n) :
    CallsBudgetAt image "fopen" (invariantSpec tid) limit (n+328+354) := by
  intro a v m bound pre s
  obtain ⟨hp,g,target,inv⟩ := pre
  obtain ⟨t,ent,game⟩ := budget (Fdopen.budget malloc) a.toContext v m bound hp s
  refine ⟨t,ent,?_⟩
  intro K L id cur only α obs base
  apply Calls.mapEnd (game K L id cur only α obs base)
  rintro events u (⟨F,o,rs,fun_,last,stk,out,post,log⟩ | ⟨_,_,no,_⟩)
  · exact CallsEnd.of_returnThread ⟨F,fun_,last,stk,out⟩ ⟨post,Result.preserve post.2 g target inv⟩ log
  · exact no.elim

/-- Public fopen reconstructs the FILE list, descriptor and tty invariants
after the syscall, malloc, insertion or cleanup on every admitted return. -/
theorem invariantContract {tid} (malloc : SatisfiesCalls image "malloc" (Fdopen.allocator tid)) :
    SatisfiesCalls image "fopen" (invariantSpec tid) := by
  intro limit; obtain ⟨n,run⟩ := malloc limit; exact ⟨n+328+354,invariantBudget run⟩

/-- The public checkpoint and tokenizer opens use malloc's ordinary heap
contract, including its clear direction bit on return. -/
theorem invariantOfHeap {tid} (heap : Mallocng.HeapContracts image (FileHeap.rule tid)) :
    SatisfiesCalls image "fopen" (invariantSpec tid) :=
  invariantContract (FileHeap.mallocPublic heap)

end ProvableZdr.Llama2c.Musl.Stdio.Fopen
