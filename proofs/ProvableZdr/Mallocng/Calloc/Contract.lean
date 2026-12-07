import ProvableZdr.Mallocng.Calloc.AfterMalloc

namespace ProvableZdr.Mallocng.Calloc
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Call Regs StepsLe ExecWithin KeptBytes CalleeSavedKept)
open ProvableZdr.Llama2c.StackWords

set_option maxRecDepth 8192

theorem enter0 (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    Thread.enterFn image "calloc" v m s = some (blk 0 Fn.calloc.b0 v m s) := by
  rw [Thread.enterFn_of_func lookup]; rfl

noncomputable def mallocBudget (Rule : KernelState × Decision → Prop) :=
  3+(1+callsBudget image "malloc" (mallocSpec Rule) 0+1+afterBudget)

theorem malloc_segment {c v Rule} (hp : HeapPre c c.call.args c.call.mem callocScratch (some (count c.call)))
    (rule : HeapRuleAt c.call.mem.current Rule) (fits : count c.call < 2^64) (input : incoming v = first c.call)
    (malloc : SatisfiesCalls image "malloc" (mallocSpec Rule))
    {K : Knows} {L : Lifting image K} {tid : Tid} (entry : CallsTaskEntry c.call.mem tid)
    {α : Type} (obs : KernelState → Decision → List α) (acc : List α) (stack : List (Frame KernelData)) :
    CallsSegment L tid obs (CallsEnd image (callocSpec Rule) c stack tid obs acc) (mallocBudget Rule) acc
      (blk 2 Fn.calloc.b2 v (prologue c.call) stack) := by
  obtain ⟨u,call,site⟩ := malloc_site hp input fits stack
  let d := inner c u
  have prep := site.pre hp rule
  have sym : image.func "malloc" = some (Fn.malloc.ir place_malloc) :=
    Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.malloc.fn,place_malloc⟩)
      (i:=entries.findIdx (fun (e : X86Proofs.VM.Entry KernelData) => e.fn.name == "malloc")) rfl
  have present : ∃ t, Thread.enterFn image "malloc" u d.call.mem (.call "calloc" 3 (some ⟨64,mallocPC⟩)::stack)=some t := by
    rw [Thread.enterFn_of_func sym]; exact ⟨_,rfl⟩
  obtain ⟨t,entered⟩ := present
  obtain ⟨n,w,path,bound,last,fn,frames,_⟩ := steps_to_last (t:=blk 2 Fn.calloc.b2 v (prologue c.call) stack) lookup
    (by rw [call]; change Thread.Outcome.ofOption (Thread.enterFn image "malloc" u d.call.mem _) ≠ .stuck; rw [entered]; simp)
  have loc : ExpiryLocalImage image → ExpiryLocal image.code (blk 2 Fn.calloc.b2 v (prologue c.call) stack).cursor.body :=
    fun yes => yes "calloc" _ 2 _ lookup rfl
  have short : n ≤ 3 := Nat.le_trans (Nat.le_of_lt bound) (by change max 1 ((Fn.calloc.ir place_calloc).counts 2).length ≤ 3; decide)
  refine (CallsInvariant.steps (b:=1+callsBudget image "malloc" (mallocSpec Rule) 0+1+afterBudget) loc path ?_).mono
    (Nat.add_le_add_right short _)
  obtain ⟨W,kb,_⟩ := entry_saves hp mallocPC
  obtain ⟨backing,eq⟩ := kb.eq
  have task : CallsTaskEntry d.call.mem tid := entry.of_tasks (by change (pushed c.call mallocPC).current=_; rw [eq])
    (by change (pushed c.call mallocPC).tasks=_; rw [eq])
  apply SatisfiesCalls.call_cont malloc (c:=d) (cont:=3) (guard:=some ⟨64,mallocPC⟩) (Nat.zero_le _) prep task.current task.alone
    (fun hi => (stepsN_expiredKernel hi (loc hi) path 0 {} ⟨.monotonic,0⟩ default).2.1)
    (by rw [last,call,fn,frames]; rfl)
  · intro out rs post
    obtain ⟨tag,final,ex,good⟩ := after_malloc hp site fits post
    rw [fn,frames]
    refine ⟨_,ret_call_next image "calloc" 3 _ stack out _ (Fn.calloc.b3 place_calloc)
      (by rw [tag]; simp [Frame.accepts]) lookup rfl,?_⟩
    exact ProvableZdr.Llama2c.Musl.Mman.tail_returned (S:=callocSpec Rule) (acc:=acc) (rs:=rs)
      ex rfl (fun hi => hi "calloc" _ 3 _ lookup rfl) good (post_expiry Rule c rs)
  · intro _ _ _ h; exact h.elim

/-- The public release symbol, under precisely the allocator contract used by HeapContracts. -/
theorem calloc_satisfies {Rule : KernelState × Decision → Prop}
    (malloc : SatisfiesCalls image "__libc_malloc_impl" (mallocSpec Rule)) :
    SatisfiesCalls image "calloc" (callocSpec Rule) := by
  intro limit; refine ⟨24+9+mallocBudget Rule,?_⟩
  intro c args m _ pre stack
  obtain ⟨rfl,rfl⟩ := pre.1.holds
  have enter := enter0 c.call.args c.call.mem stack
  refine ⟨_,enter,?_⟩; apply CallsBudgetAt.of_entry
  intro K L tid task α obs acc
  by_cases fits : count c.call < 2^64
  · obtain ⟨v,run,input⟩ := entry_path pre.1
    rw [ite_eq_left fits] at run
    obtain ⟨n,small,steps⟩ := run
    have front : StepsN image n (blk 0 Fn.calloc.b0 c.call.args c.call.mem stack) (blk 2 Fn.calloc.b2 v (prologue c.call) stack) := steps.append stack
    exact (CallsInvariant.steps (fun loc => loc.enterFn enter) front
      (malloc_segment pre.1 pre.2 fits input (public_malloc_of_impl malloc) task obs acc stack)).mono (by omega)
  · obtain ⟨o,run,post⟩ := overflow_post (Rule:=Rule) pre.1 fits
    have seg := ProvableZdr.Llama2c.Musl.Mman.tail_returned (S:=callocSpec Rule) (rs:=[]) (s:=stack) (acc:=acc) (L:=L) (tid:=tid) (obs:=obs)
      run rfl (fun loc => loc.enterFn (enter0 c.call.args c.call.mem [])) post (post_expiry Rule c [])
    simp only [callsObserved,List.flatMap_nil,List.append_nil] at seg
    exact seg.mono (by omega)

end ProvableZdr.Mallocng.Calloc

namespace ProvableZdr.Mallocng
open LinuxUser LinuxUserProofs.VM ProvableZdr.Llama2c.Img

/-- The verified release and calloc paths complete the public allocator interface once malloc is supplied. -/
theorem heapContracts_of_malloc {Rule : KernelState × Decision → Prop}
    (malloc : SatisfiesCalls image "__libc_malloc_impl" (mallocSpec Rule)) : HeapContracts image Rule :=
  ⟨malloc,Calloc.calloc_satisfies malloc,Free.free_satisfies Rule⟩

end ProvableZdr.Mallocng
