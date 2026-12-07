import ProvableZdr.Mallocng.Public.ParentChildResult
import ProvableZdr.Mallocng.AllocMeta.Entry
import ProvableZdr.Llama2c.Calls.Segments

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word Range NumDisjoint savedControls ExecWithin StepsLe)
open AllocSlot hiding blk

theorem parent_call_segment {name : Sym} {spec : CallsSpec} {F : Func KernelData} {args m t cont guard}
    {K : Knows} {L : Lifting image K} {tid : Tid} {α : Type} {obs : KernelState → Decision → List α}
    {Q : List α → Thread KernelData → Prop} {acc : List α} {steps budget : Nat}
    (sat : SatisfiesCalls image name spec) {d : spec.Ctx}
    (hF : image.func t.fn=some F) (bound : max 1 ((F.counts t.label).length-t.index)≤steps)
    (locality : ExpiryLocalImage image → ExpiryLocal image.code t.cursor.body)
    (call : t.blockStep image=.ofOption (Thread.enterFn image name args m (.call t.fn cont guard::t.stack)))
    (size : spec.size d≤0) (pre : spec.pre d args m) (task : CallsTaskEntry m tid)
    (resume : ∀ o zs, spec.post d o zs → ∃ z, Thread.ret image (.call t.fn cont guard::t.stack) o=.next z ∧
      CallsSegment L tid obs Q budget (acc++callsObserved obs zs) z)
    (noExit : ∀ u zs, ¬spec.exit d tid u zs) :
    CallsSegment L tid obs Q (steps+1+callsBudget image name spec 0+1+budget) acc t := by
  obtain ⟨_,entered,_⟩ := sat.budget 0 d args m size pre (.call t.fn cont guard :: t.stack)
  obtain ⟨k,u,path,hk,last,fn,frames,_⟩ := steps_to_last hF (by rw [call,entered];simp)
  refine (CallsInvariant.steps (b:=1+callsBudget image name spec 0+1+budget) locality path ?_).mono (by omega)
  apply SatisfiesCalls.call_cont sat size pre task.current task.alone
    (fun hi => (stepsN_expiredKernel hi (locality hi) path 0 {} ⟨.monotonic,0⟩ default).2.1)
    (by rw [last,call,fn,frames])
  · intro o zs post;rw [fn,frames];exact resume o zs post
  · intro u zs _ out;exact (noExit u zs out).elim

theorem parent_task {c m H tid} (view : MemoryState c m H) (task : CallsTaskEntry c.call.mem tid) :
    CallsTaskEntry m tid :=
  ⟨view.frame.kernel.current.trans task.current,view.frame.kernel.taskAlone task.alone⟩

theorem parent_terminal {x : ParentInvocation} {rank bound label args m out J zs}
    {body : Placement → Body KernelData} (loc : (Fn.alloc_slot.ir place_alloc_slot).blocks label=some (body place_alloc_slot))
    (run : ExecWithin image bound (AllocSlot.blk label body args m []) out)
    (result : ParentOutput x.c x.home x.d x.H x.sc x.n x.depth out J) (trace : ∀ r∈zs, SiteReply x.c.E x.c.call.mem.current r)
    (s : Frames) {K : Knows} {L : Lifting image K} {tid : Tid} {α : Type} {obs : KernelState → Decision → List α}
    (acc : List α) :
    CallsSegment L tid obs (CallsEnd (K:=K) image (parentRunSpec rank) x s tid obs acc) bound (acc++callsObserved obs zs)
      (AllocSlot.blk label body args m s) := by
  exact ProvableZdr.Llama2c.Musl.Mman.tail_returned run rfl (fun hi => hi "alloc_slot" _ label _ func_alloc_slot loc)
    (show (parentRunSpec rank).post x out zs from ⟨trace,J,result⟩) (fun o => parent_run_expiry rank x o zs)

theorem parent_steps {k b : Nat} {t u : Thread KernelData} {α : Type} {K : Knows} {L : Lifting image K}
    {tid : Tid} {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    (path : StepsLe image k t u) (locality : ExpiryLocalImage image → ExpiryLocal image.code t.cursor.body)
    (next : CallsSegment L tid obs Q b acc u) : CallsSegment L tid obs Q (k+b) acc t := by
  obtain ⟨j,le,steps⟩ := path
  exact (CallsInvariant.steps locality steps next).mono (by omega)

end ProvableZdr.Mallocng.Malloc.Public
