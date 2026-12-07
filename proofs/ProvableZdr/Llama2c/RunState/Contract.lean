import ProvableZdr.Llama2c.RunState.Finish

namespace ProvableZdr.Llama2c.RunState
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Img.Fn.malloc_run_state

/-- The label and body of each successor must match the next entry. -/
inductive Route : Nat → Body KernelData → List Field → Type where
  | finish : Route 17 (b17 π) []
  | call (f : Field) {xs} : Route (f.label+1) f.afterBody xs → Route f.label f.body (f::xs)

noncomputable def route : Route 1 (b1 π) Field.all :=
  .call .x (.call .xb (.call .xb2 (.call .hb (.call .hb2 (.call .xq (.call .xs (.call .hq
    (.call .hs (.call .q (.call .k (.call .v (.call .att (.call .logits (.call .keyCache (.call .valueCache .finish)))))))))))))))

noncomputable def walkCostWith (tail : Nat) : Nat → Nat
  | 0 => tail
  | n+1 => 10+(callsBudget Img.image "calloc" Field.allocSpec 0+(walkCostWith tail n+1))

noncomputable abbrev walkCost := walkCostWith finishCost

/-- The native sixteen-call walk. Both the return post and the message path
    belong to the caller-supplied final guard at label 17. -/
theorem walkFields (mallocA : SatisfiesCalls Img.image "__libc_malloc_impl" (mallocSpec replyRule))
    {K : Knows} {L : Lifting Img.image K} {p : Plan} {s : Frames} {α : Type}
    {obs : KernelState → Decision → List α} {base : List α} {endCost : Nat}
    {Q : List α → Thread KernelData → Prop}
    (allocate : ∀ f v m H g, p.holds f.label v m H g → AllocationAt p f v m H g)
    (done_ : ∀ v m H g, p.holds 17 v m H g → g.map Grant.field = Field.all →
      SafeLog (observations g) → H.allocs = allocated p.initial.allocs g → CallsTaskEntry m p.tid →
      CallsSegment L p.tid obs Q endCost (base++callsObserved obs (observations g)) (block 17 (b17 π) v m s))
    {i b xs} (path : Route i b xs) {v m H g} (held : p.holds i v m H g)
    (order : g.map Grant.field++xs=Field.all) (safe : SafeLog (observations g))
    (allocs : H.allocs=allocated p.initial.allocs g) (active : CallsTaskEntry m p.tid) :
    CallsSegment L p.tid obs Q (walkCostWith endCost xs.length)
      (base++callsObserved obs (observations g)) (block i b v m s) := by
  induction path generalizing v m H g with
  | finish => exact done_ _ _ _ _ held (by simpa only [List.append_nil] using order) safe allocs active
  | @call f xs tail ih =>
    obtain ⟨room,input,admits⟩ := allocate f _ _ _ _ held
    apply Field.callocGame mallocA obs (base++callsObserved obs (observations g)) _ f v m s (walkCostWith endCost xs.length) room input active
    intro w args
    obtain ⟨tp,keep,pre,next⟩ := admits w args
    refine ⟨⟨f.child v w m,p.env,H,tp,keep⟩,rfl,pre,?_⟩
    intro o rs H' trace heap kept live access now
    let e : Grant := ⟨f,word o.values 0,rs⟩
    have more := next o rs H' trace heap kept live access
    have full : (g++[e]).map Grant.field++xs=Field.all := by
      simpa only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append,e] using order
    have obs' : observations (g++[e])=observations g++rs := by simp [observations,e]
    have live' : H'.allocs=allocated p.initial.allocs (g++[e]) := by
      change H'.allocs=(if word o.values 0=0 then H.allocs else (word o.values 0,f.bytes)::H.allocs) at live
      simpa only [allocated,List.foldl_append,List.foldl_cons,List.foldl_nil,e,allocs] using live
    have done_ := ih more full (obs' ▸ safeAppend safe trace.allowed) live' now
    simpa only [observations,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      callsObserved,List.append_assoc] using done_

/--  supplies its public allocator implementation. All sixteen
    calloc sites execute before the analyzed branch to return or exit(1). -/
theorem contract (mallocA : SatisfiesCalls Img.image "__libc_malloc_impl" (mallocSpec replyRule)) :
    SatisfiesCalls Img.image "malloc_run_state" spec := by
  intro _
  refine ⟨10+walkCost Field.all.length,?_⟩
  intro p v m _ pre s
  obtain ⟨⟨rfl,rfl⟩,ready⟩ := pre
  refine ⟨_,enter p.outer s,?_⟩
  intro K L tid current alone α obs base
  obtain rfl := Option.some.inj (current.symm.trans ready.task)
  obtain ⟨w,⟨k,bound,path⟩,start⟩ := prologue p.outer s ready.saves ready.dim
  have after : CallsTaskEntry (saved p.outer) p.tid := by
    obtain ⟨_,eq⟩ := (StackWords.save_kept p.outer (savedWords p.outer) p.outer.mem).eq
    unfold saved; rw [eq]; exact (show CallsTaskEntry p.outer.mem p.tid from ⟨current,alone⟩).of_tasks rfl rfl
  have run := walkFields (p:=p) (L:=L) (s:=s) (obs:=obs) (base:=base) mallocA ready.allocate
    (fun _ _ _ _ held order safe allocs active => finish (ready.finish _ _ _ _ held) order safe allocs active)
    route (ready.start w start) rfl
    (by intro r h; contradiction) rfl after
  have full := (CallsInvariant.steps (fun loc => loc "malloc_run_state" _ 0 _ lookup rfl) path run).mono
    (Nat.add_le_add_right bound (walkCost Field.all.length))
  simpa only [observations,callsObserved,List.flatMap_nil,List.append_nil] using full

end ProvableZdr.Llama2c.RunState
