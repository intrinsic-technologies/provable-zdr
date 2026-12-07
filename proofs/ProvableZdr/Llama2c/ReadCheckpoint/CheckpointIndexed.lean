import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFdopenReturn
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHeap
import ProvableZdr.Llama2c.CallLegs.InvocationReceipts

namespace ProvableZdr.Llama2c.ReadCheckpoint

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Musl.Stdio Mallocng ScratchDepth Img

def checkpointFileInvocation (entry : List Decision) (x : State image) (outer : List (Frame KernelData)) :
    HeapInvocation := ⟨⟨entry,some 1264,OpenEntry.calledPC true⟩,x,OpenEntry.calledFrame true :: outer⟩

theorem checkpointFileResume {l : Launch} {ds from_ start outer I suffix active pending}
    {a : Fdopen.Context} {v} (entry : OpenEntry.Entry a.caller) (live : OpenEntry.Live a.caller true v)
    (old : HeapAt l from_ a.H) (budget : BudgetAt l .checkpoint a.H) (env : a.E = heapEnv l)
    (tracked : ∀ p z u o i y, I p z → Running z l.tid u →
      ReturnThread image (OpenEntry.calledFrame true :: outer) o u →
      (linuxUserVM image instrs.knows).step z (.run i) = .next y [] →
      I (p ++ [.run i]) y → Running y l.tid (Fdopen.block 3 Fn.__fdopen.b3 o.values o.store outer) →
      Agrees instrs.lifting y → (Ladder.trace P l.initial ((ds ++ p) ++ [.run i])).ending = .exhausted →
      atPrefix l ((ds ++ p) ++ [.run i]) = y.machine → (∃ J, HeapPost (a.heap v) o J 720) →
      let r : InvocationReturn := ⟨checkpointFileInvocation from_ start outer,ds ++ p,z,.run i,y⟩
      InvocationLedger l ds r.finish y active (r :: pending) ∧ r.Physical l ∧
        word o.values 0 = reg (atPrefix l r.finish) .rax)
    (next : ∀ p i y o rs J, I (p ++ [.run i]) y →
      Running y l.tid (Fdopen.block 3 Fn.__fdopen.b3 o.values o.store outer) →
      (firstFileSpec (FileHeap.rule l.tid)).post (a.heap v) o rs →
      NativeReplies l from_ (ds ++ p) rs →
      HeapPost (a.heap v) o J 720 → HeapAt l ((ds ++ p) ++ [.run i]) J → BudgetAt l .weights J →
      ((word o.values 0 = 0 ∧ J.allocs = a.H.allocs) ∨
        NewAlloc a.E o.store a.H J (word o.values 0) 1264 ∧
          ∀ d : HeapCall, d.H = J → Free.MappedAllocation d (word o.values 0)) →
      InvocationLedger l ds ((ds ++ p) ++ [.run i]) y active pending →
      IndexedToCut l .weights (Here carry l .weights) ((ds ++ p) ++ [.run i]) y.machine suffix) :
    IndexedResume l instrs .weights (Here carry l .weights) ds from_ I (firstFileSpec (FileHeap.rule l.tid))
      (a.heap v) (OpenEntry.calledFrame true :: outer) suffix := by
  intro p z u o rs inv _ _ _ run _ ret post history
  obtain ⟨pop,J,hp,result⟩ := checkpointFdopenFirstRet entry live post outer
  refine ⟨_,pop,?_⟩
  intro i y _ go kept agree returned _ ex atY stored
  obtain ⟨ledger,physical,rax⟩ := tracked p z u o i y inv run ret go kept returned agree ex atY ⟨J,hp⟩
  obtain ⟨receipt,sealed⟩ := ledger.seal physical
  have size : (word (a.heap v).call.args 7).toNat = 1264 := by
    change (word v 7).toNat = 1264
    rw [live.di]
    rfl
  obtain ⟨heap,paid⟩ := checkpointMallocPop old budget env size receipt hp stored rax
  exact next p i y o rs J kept returned post history hp heap paid result sealed

/-- Play the first FILE malloc at its actual caller stack, with the budget
    of the mapped-owner contract and site coverage on the same prefix. -/
theorem checkpointFileToCut {l : Launch} {ds p x t outer I suffix}
    {F : CallerFrame l instrs (Here carry l .weights)} {a : Fdopen.Context} {v}
    (handoff : NativeHandoff l instrs .weights (Here carry l .weights) ds F I
      (NativeEnd l instrs (firstFileSpec (FileHeap.rule l.tid)) (a.heap v) (OpenEntry.calledFrame true :: outer)))
    (pre : (firstFileSpec (FileHeap.rule l.tid)).pre (a.heap v) v x.machine.external)
    (enter : Thread.enterFn image "malloc" v x.machine.external (OpenEntry.calledFrame true :: outer) = some t)
    (ex : (Ladder.trace P l.initial (ds ++ p)).ending = .exhausted)
    (atX : atPrefix l (ds ++ p) = x.machine) (inv : I p x)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (room : F.expiryBudget ≤ suffix)
    (resume : IndexedResume l instrs .weights (Here carry l .weights) ds (ds ++ p) I
      (firstFileSpec (FileHeap.rule l.tid)) (a.heap v) (OpenEntry.calledFrame true :: outer) suffix) :
    IndexedToCut l .weights (Here carry l .weights) (ds ++ p) x.machine
      (suffix + 1 + callsBudget image "malloc" (firstFileSpec (FileHeap.rule l.tid)) 0) := by
  obtain ⟨u,entered,game⟩ := (firstFile_satisfies (FileHeap.rule l.tid)).budget 0 _ _ _
    (Nat.le_refl _) pre (OpenEntry.calledFrame true :: outer)
  obtain rfl := Option.some.inj (entered.symm.trans enter)
  exact allocatorToCutAndSites handoff (game _ instrs.lifting l.tid run.current only _ ReplyHistory [])
    ex atX inv ag run only room (fun _ _ h => h.elim) resume

end ProvableZdr.Llama2c.ReadCheckpoint
