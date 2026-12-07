import ProvableZdr.Llama2c.Basic.Contracts
import ProvableZdr.Llama2c.ReadCheckpoint.Lift
import ProvableZdr.Llama2c.Musl.Stdio.FopenInvariantCall
import ProvableZdr.Llama2c.Musl.Stdio.FcloseInvariantCall

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Mallocng

private abbrev heapSpec (free : Bool) (rule : KernelState × Decision → Prop) :=
  if free then freeSpec rule else mallocSpec rule

/-- Keep the original implementation budget while presenting each concrete
allocator reply under the FILE caller's rule. Both sides admit the same
allocator outcome and reply history. -/
private theorem fileHeapBudget {limit n} (free : Bool) (tid : Tid)
    (run : CallsBudgetAt image (FileHeap.implName free) (heapSpec free replyRule) limit n) :
    CallsBudgetAt image (FileHeap.implName free) (heapSpec free (FileHeap.rule tid)) limit n := by
  cases free
  all_goals
    intro c args m size pre s
    have cover : HeapRuleAt c.call.mem.current (FileHeap.rule tid) := by
      first | exact pre.2 | exact pre.2.2
    obtain ⟨u,ent,body⟩ := run c args m size (by
      first | exact ⟨pre.1,heapReplyRule _⟩ | exact ⟨pre.1,pre.2.1,heapReplyRule _⟩) s
    refine ⟨u,ent,?_⟩
    intro K L task cur only α obs base
    apply Calls.mapEnd (body K L task cur only α obs base)
    rintro events t (⟨F,o,rs,fn_,last,stack,out,post,log⟩ | ⟨_,_,no,_⟩)
    · exact CallsEnd.of_returnThread ⟨F,fn_,last,stack,out⟩ ⟨HeapTrace.of_replies cover post.1.replies,post.2⟩ log
    · exact no.elim

/-- Each task's actual fopen and fclose rows follow from the single frozen
heap family. The bounds are uniform in the task, as required by byTask. -/
theorem checkpointStdioBudgets (heap : HeapContracts image replyRule) (limit : Nat) :
    (∃ n, ∀ tid, CallsBudgetAt image "fopen" (Fopen.invariantSpec tid) limit n) ∧
    (∃ n, ∀ tid, CallsBudgetAt image "fclose" (Fclose.invariantSpec tid) limit n) := by
  obtain ⟨n,malloc⟩ := heap.malloc limit
  obtain ⟨k,free⟩ := heap.free limit
  exact ⟨⟨_,fun tid => Fopen.invariantBudget (FileHeap.publicBudget false (fileHeapBudget false tid malloc))⟩,
    ⟨_,fun tid => Fclose.invariantBudget (FileHeap.publicBudget true (fileHeapBudget true tid free))⟩⟩

theorem checkpointStdioContracts (heap : HeapContracts image replyRule) (tid : Tid) :
    SatisfiesCalls image "fopen" (relax (Fopen.invariantSpec tid)) ∧
    SatisfiesCalls image "fclose" (relax (Fclose.invariantSpec tid)) := by
  constructor
  · apply relax_satisfies
    intro limit; obtain ⟨n,budget⟩ := (checkpointStdioBudgets heap limit).1
    exact ⟨n,budget tid⟩
  · apply relax_satisfies
    intro limit; obtain ⟨n,budget⟩ := (checkpointStdioBudgets heap limit).2
    exact ⟨n,budget tid⟩

end ProvableZdr.Llama2c.ReadCheckpoint
