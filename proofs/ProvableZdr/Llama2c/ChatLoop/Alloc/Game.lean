import ProvableZdr.Llama2c.ChatLoop.Alloc.Guide
import ProvableZdr.Llama2c.Musl.Stdio.HeapTail

namespace ProvableZdr.Llama2c.ChatLoop.Alloc
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Mallocng (HeapState HeapEnv HeapPre HeapPost)

structure AtGuide (c : Call) (E : HeapEnv) (H : HeapState) (tp : BitVec 64) (ck : Range) (rest : List Range)
    (tid : Tid) (o : Output Value KernelData Reg.count) (H' : HeapState) (rs : List (KernelState × Decision))
    (v : Regs) (rule : KernelState × Decision → Prop := Musl.Stdio.FileHeap.rule tid) : Prop where
  calls : ∀ r∈rs, rule r
  heap : HeapPost (Alloc.heap c E H tp ck rest) o H'
  live : Mallocng.BytesKept (stored c) o.store H.allocs
  result : (word o.values 0=0 ∧ H'.allocs=H.allocs) ∨ Mallocng.NewAlloc E o.store H H' (word o.values 0) 4608
  checkpoint : (∀ r∈H'.regions, NumDisjoint ck r.range) ∧ Readable o.store ck.1 ck.2
  invariant : Mallocng.HeapInv E (bufferSaved c o) H'
  sys : Mallocng.HeapSys (bufferSaved c o)
  caller : Locals c (bufferSaved c o)
  tokens : memLoad (bufferSaved c o) (sp c+8) 64=word o.values 0
  writable : Musl.Fmt.Region (bufferSaved c o) (sp c) 2384
  push : Musl.Fmt.Region (bufferSaved c o) (sp c-8) 8
  kept : Keep o.values v
  df : v[22].get 1=0

/-- Compose the release chat prologue, A's allocator at its public symbol,
    the guarded hardware return, and both branches to the system guide. Each
    admitted reply supplies its own output pointer and exact syscall history. -/
theorem toSystemGuide {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {base : List α}
    {c : Call} {E H tp ck rest rule} (A : Mallocng.HeapContracts Img.image rule) (cover : Mallocng.HeapRuleAt (some tid) rule)
    (room : Room c) (code : E.code=Img.code) (steps : (word c.args 9).setWidth 32=512) (system : word c.args 8=0)
    (pre : HeapPre (heap c E H tp ck rest) (args c) (stored c))
    (high : 0x419000≤(sp c).toNat) (apart : ∀ e∈Img.code, NumDisjoint (e.1,1) (sp c,2384))
    (below : ∀ e∈Img.code, NumDisjoint (e.1,1) (sp c-8,8)) (task : CallsTaskEntry c.mem tid)
    (s : List (Frame KernelData)) {b : Nat}
    (next : ∀ o H' rs v, AtGuide c E H tp ck rest tid o H' rs v rule →
      CallsSegment L tid obs Q b (base++callsObserved obs rs) (guide v (bufferSaved c o) s)) :
    CallsSegment L tid obs Q
      (callsBudget Img.image "malloc" (Mallocng.mallocSpec rule) 0+b+23) base (start c s) := by
  let a := heap c E H tp ck rest
  let n := callsBudget Img.image "malloc" (Mallocng.mallocSpec rule) 0
  obtain ⟨backing,mem⟩ := (frame c).eq
  have t : CallsTaskEntry (stored c) tid := task.of_tasks (by rw [mem]) (by rw [mem])
  have publicMalloc : SatisfiesCalls Img.image "malloc" (Mallocng.mallocSpec rule) := by
    intro limit
    obtain ⟨cost,body⟩ := A.malloc limit
    exact ⟨1+cost,Musl.Stdio.FileHeap.publicBudget false body⟩
  obtain ⟨child,entered,run⟩ := publicMalloc.budget 0 a (args c) (stored c) (Nat.le_refl 0) ⟨pre,t.current ▸ cover⟩ (frames s)
  have id := Option.some.inj (entered.symm.trans (mallocEntry c s))
  subst child
  have atCall := run K L tid t.current t.alone α obs base
  have continued : CallsSegment L tid obs Q (n+(b+6)) base (atMalloc c s) := by
    apply atCall.thenNext
    intro acc u last
    rcases last.returnOrStop with ⟨o,rs,ret,post,rfl⟩|⟨_,_,impossible,_⟩
    · obtain ⟨trace,H',alloc,live,outcome⟩ := post
      have atStack := stackAfter room code pre alloc apart
      have push := pushAfter room code pre alloc below
      have stable := heapAfterSave alloc atStack.1 high
      obtain ⟨v,path,k,df,pointer⟩ := toGuide alloc.returns steps system atStack.1 s
      have here : AtGuide c E H tp ck rest tid o H' rs v rule :=
        ⟨trace.allowed,alloc,live,outcome,checkpointKept alloc,stable.1,stable.2,localsAfterSave atStack.1 atStack.2,pointer,
         atStack.1.store _ _,push.store _ _,k,df ▸ alloc.df⟩
      obtain ⟨j,bound,execution⟩ := path
      have tail := next o H' rs v here
      have resumedPath := CallsInvariant.steps (fun loc => loc "chat" _ 2 _ ForwardSite.lookup rfl) execution tail
      have actual := ret.step.trans (back room alloc.returns s)
      exact .step actual (resumedPath.mono (by omega))
    · exact False.elim impossible
  obtain ⟨j,bound,path⟩ := setup room s
  exact (CallsInvariant.steps (fun loc => loc.enterFn (startEntry c s)) path continued).mono (by dsimp [n] at *; omega)

end ProvableZdr.Llama2c.ChatLoop.Alloc
