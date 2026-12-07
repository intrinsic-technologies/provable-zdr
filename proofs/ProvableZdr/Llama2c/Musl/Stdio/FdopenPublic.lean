import ProvableZdr.Llama2c.Musl.Stdio.FdopenAlloc
import ProvableZdr.Llama2c.Musl.Stdio.Direction

namespace ProvableZdr.Llama2c.Musl.Stdio.Fdopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

theorem mallocPC {c v} (h : OpenEntry.Entry c) (r : OpenEntry.Live c true v) :
    memLoad (OpenEntry.callMem c true) (word v 4) 64=OpenEntry.calledPC true := by
  rw [r.stack,OpenEntry.callMem,OpenEntry.callSpills,save_append]
  exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ ((save_kept c (OpenEntry.searched c true) c.mem).writable
    (h.room.write 6 (by decide)))

/-- The public __fdopen game adds 328 decisions to the allocator budget.
Its ordinary FILE failure and its successful insertion cover every return of
the malloc contract with that call's exact observations. -/
theorem budget {thread limit n} (malloc : CallsBudgetAt image "malloc" (allocator thread) limit n) :
    CallsBudgetAt image "__fdopen" (spec thread) limit (n+328) := by
  intro a v m limit_ pre s
  obtain ⟨⟨rfl,rfl⟩,h,current⟩ := pre
  obtain ⟨t,w,u,ent,toAlloc,path,r⟩ := OpenEntry.calls h.entry true []
  obtain ⟨t',u',start,callee,route,df⟩ := Direction.nestedPrefix (f:="__fdopen") (g:="malloc") (by decide) ent toAlloc path s
  let inner := a.heap w
  have held := save_kept a.caller (OpenEntry.callSpills a.caller true) a.caller.mem
  obtain ⟨b,mem⟩ := held.eq
  have input : inner.call.mem={a.caller.mem with backing:=b} := mem
  have selected : inner.call.mem.current = some thread := by
    rw [input]; exact current
  obtain ⟨g,entry,run⟩ := malloc inner w inner.call.mem limit_ ⟨h.heap w r df, FileHeap.heapRule selected⟩ (OpenEntry.calledFrame true::s)
  have matchEntry : u'=g := Option.some.inj (callee.symm.trans entry)
  subst g
  refine ⟨t',start,?_⟩
  intro K L tid cur alone α obs acc
  have tasks : CallsTaskEntry inner.call.mem tid := (show CallsTaskEntry a.caller.mem tid from ⟨cur,alone⟩).of_tasks (by rw [input]) (by rw [input])
  have tail : CallsSegment L tid obs (CallsEnd (K:=K) image (spec thread) a s tid obs acc) (n+264) acc u' := by
    apply (run K L tid tasks.current tasks.alone α obs acc).thenNext (b:=264)
    intro observed state end_
    rcases end_.returnOrStop with ⟨mid,rs,returned,post,rfl⟩|⟨_,_,stop,_⟩
    · obtain ⟨nt,o,done_,outcome⟩ := afterMalloc h r post
      obtain ⟨_,_,heap,_⟩ := post
      have tag := heap.returns.1
      have pc : inner.call.ret=OpenEntry.calledPC true := mallocPC h.entry r
      have resume : Thread.ret image (OpenEntry.calledFrame true::s) mid=.next (block 3 Fn.__fdopen.b3 mid.values mid.store s) := by
        unfold OpenEntry.calledFrame; rw [Thread.ret_call,tag,pc,ite_eq_left (by decide),Thread.enter_of_func (OpenEntry.lookup true)]; rfl
      refine .step (returned.step.trans resume) ?_
      apply CallReturn.segment done_ rfl s nt (fun loc => loc "__fdopen" _ 3 _ lookup rfl)
      intro w ret; exact CallsEnd.of_returnThread ret outcome rfl
    · exact False.elim stop
  obtain ⟨j,cost,steps⟩ := route
  exact (CallsInvariant.steps (fun loc => loc.enterFn start) steps tail).mono (by omega)

theorem contract {tid} (malloc : SatisfiesCalls image "malloc" (allocator tid)) :
    SatisfiesCalls image "__fdopen" (spec tid) := by
  intro limit; obtain ⟨n,run⟩ := malloc limit; exact ⟨n+328,budget run⟩

theorem timerBudget {thread limit n} (malloc : CallsBudgetAt image "malloc" (allocator thread) limit n) :
    CallsBudgetAt image "__fdopen" (timerSpec thread) limit (n+328) := by
  intro a v m limit_ pre s
  obtain ⟨⟨rfl,rfl⟩,h,current⟩ := pre
  obtain ⟨t,w,u,ent,toAlloc,path,r⟩ := OpenEntry.calls h.entry true []
  obtain ⟨t',u',start,callee,route,df⟩ := Direction.nestedPrefix (f:="__fdopen") (g:="malloc") (by decide) ent toAlloc path s
  let inner := a.heap w
  have held := save_kept a.caller (OpenEntry.callSpills a.caller true) a.caller.mem
  obtain ⟨b,mem⟩ := held.eq
  have input : inner.call.mem={a.caller.mem with backing:=b} := mem
  have selected : inner.call.mem.current = some thread := by
    rw [input]; exact current
  obtain ⟨g,entry,run⟩ := malloc inner w inner.call.mem limit_ ⟨h.heap w r df, FileHeap.heapRule selected⟩ (OpenEntry.calledFrame true::s)
  have matchEntry : u'=g := Option.some.inj (callee.symm.trans entry)
  subst g
  refine ⟨t',start,?_⟩
  intro K L tid cur alone α obs acc
  have tasks : CallsTaskEntry inner.call.mem tid := (show CallsTaskEntry a.caller.mem tid from ⟨cur,alone⟩).of_tasks (by rw [input]) (by rw [input])
  have tail : CallsSegment L tid obs (CallsEnd (K:=K) image (timerSpec thread) a s tid obs acc) (n+264) acc u' := by
    apply (run K L tid tasks.current tasks.alone α obs acc).thenNext (b:=264)
    intro observed state end_
    rcases end_.returnOrStop with ⟨mid,rs,returned,post,rfl⟩|⟨_,_,stop,_⟩
    · obtain ⟨o,done_,outcome⟩ := afterMallocTimer h r post
      obtain ⟨_,_,heap,_⟩ := post
      have tag := heap.returns.1
      have pc : inner.call.ret=OpenEntry.calledPC true := mallocPC h.entry r
      have resume : Thread.ret image (OpenEntry.calledFrame true::s) mid=.next (block 3 Fn.__fdopen.b3 mid.values mid.store s) := by
        unfold OpenEntry.calledFrame; rw [Thread.ret_call,tag,pc,ite_eq_left (by decide),Thread.enter_of_func (OpenEntry.lookup true)]; rfl
      refine .step (returned.step.trans resume) ?_
      apply CallReturn.segmentReturning done_ rfl s (fun loc => loc "__fdopen" _ 3 _ lookup rfl)
      intro w actual hist ret; exact CallsEnd.of_returnThread ret ⟨o, outcome, hist, rfl⟩ rfl
    · exact False.elim stop
  obtain ⟨j,cost,steps⟩ := route
  exact (CallsInvariant.steps (fun loc => loc.enterFn start) steps tail).mono (by omega)

theorem timerContract {tid} (malloc : SatisfiesCalls image "malloc" (allocator tid)) :
    SatisfiesCalls image "__fdopen" (timerSpec tid) := by
  intro limit; obtain ⟨n,run⟩ := malloc limit; exact ⟨n+328,timerBudget run⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fdopen
