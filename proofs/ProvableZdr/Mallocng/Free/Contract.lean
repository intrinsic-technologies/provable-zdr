import ProvableZdr.Mallocng.Free.UnmapReturn

/-! The every-reply public contract for the release binary's mallocng free. -/

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Call Regs StepsLe)
open ProvableZdr.Llama2c.Musl.Mman.Unmap

noncomputable def mappedBudget := 10 + (1 + callsBudget image "__munmap" munmapDFSpec 0 + 1 + 10)

theorem mapped_segment_of_site {c g s mi H v m Rule} (hp : HeapPre c c.call.args c.call.mem freeScratch none)
    (ptr : s.ptr = word c.call.args 7) (rule : ∀ a, SiteReply c.E c.call.mem.current a → Rule a)
    (ready : Released c g s mi H v m) (nz : mi.2 ≠ 0) (ax : word v 0 = errnoAddr c.tp)
    {K : Knows} {L : Lifting image K} {tid : Tid} (entry : CallsTaskEntry c.call.mem tid)
    {α : Type} (obs : KernelState → Decision → List α) (acc : List α) (stack : List (Frame KernelData)) :
    CallsSegment L tid obs (CallsEnd image (freeSpec Rule) c stack tid obs acc) mappedBudget acc
      (blk 34 Fn.__libc_free.b34 v m stack) := by
  obtain ⟨d,r,call,site⟩ := unmap_site hp ready nz ax stack
  have entered : Thread.enterFn image "__munmap" d.args d.mem (.call "__libc_free" 35 (some ⟨64,unmapPC⟩) :: stack) =
      some (uBlock 0 Fn.__munmap.b0 d.args d.mem (.call "__libc_free" 35 (some ⟨64,unmapPC⟩) :: stack)) := by
    rw [Thread.enterFn_of_func func___munmap]; rfl
  obtain ⟨n,u,path,bound,last,fn,frames,_⟩ := steps_to_last (t := blk 34 Fn.__libc_free.b34 v m stack)
    func_free (by rw [call,entered]; simp)
  have loc : ExpiryLocalImage image → ExpiryLocal image.code (blk 34 Fn.__libc_free.b34 v m stack).cursor.body :=
    fun yes => yes "__libc_free" _ 34 _ func_free rfl
  have small : n ≤ 10 := Nat.le_trans (Nat.le_of_lt bound)
    (by change max 1 ((Fn.__libc_free.ir place___libc_free).counts 34).length ≤ 10; decide)
  refine (CallsInvariant.steps (b := 1 + callsBudget image "__munmap" munmapDFSpec 0 + 1 + 10) loc path ?_).mono
    (Nat.add_le_add_right small _)
  obtain ⟨W,kb,pure⟩ := site.ready.frame
  obtain ⟨b,be⟩ := kb.eq
  have task : CallsTaskEntry d.mem tid := entry.of_tasks (by rw [be]) (by rw [be])
  apply SatisfiesCalls.call_cont munmap_df_satisfies (c := d) (Nat.zero_le _) site.pre task.current task.alone
    (fun hi => (stepsN_expiredKernel hi (loc hi) path 0 {} ⟨.monotonic,0⟩ default).2.1)
    (by rw [last,call,fn,frames])
  · intro o rs post
    obtain ⟨tag,final,ex,good⟩ := mapped_return_of_site site hp ptr rule post
    rw [fn,frames]
    refine ⟨_,ret_call_next image "__libc_free" 35 _ stack o _ (Fn.__libc_free.b35 place___libc_free)
      (by rw [tag]; simp [Frame.accepts]) func_free rfl,?_⟩
    exact ProvableZdr.Llama2c.Musl.Mman.tail_returned (S := freeSpec Rule) (acc := acc) (rs := rs)
      ex rfl (fun hi => hi "__libc_free" _ 35 _ func_free rfl) good (post_expiry Rule c rs)
  · intro _ _ _ h; exact h.elim

theorem mapped_segment {c g s mi H v m Rule} (hp : HeapPre c c.call.args c.call.mem freeScratch none)
    (ptr : s.ptr = word c.call.args 7) (rule : HeapRuleAt c.call.mem.current Rule)
    (ready : Released c g s mi H v m) (nz : mi.2 ≠ 0) (ax : word v 0 = errnoAddr c.tp)
    {K : Knows} {L : Lifting image K} {tid : Tid} (entry : CallsTaskEntry c.call.mem tid)
    {α : Type} (obs : KernelState → Decision → List α) (acc : List α) (stack : List (Frame KernelData)) :
    CallsSegment L tid obs (CallsEnd image (freeSpec Rule) c stack tid obs acc) mappedBudget acc
      (blk 34 Fn.__libc_free.b34 v m stack) :=
  mapped_segment_of_site hp ptr (fun a h => rule a h.1) ready nz ax entry obs acc stack

private theorem free_with_rule (Rule : KernelState × Decision → Prop) (policy : HeapEnv → KernelState × Decision → Prop)
    (cover : ∀ c : HeapCall, HeapRuleAt c.call.mem.current Rule → ∀ a, SiteReply c.E c.call.mem.current a → policy c.E a) :
    SatisfiesCalls (mayFault := false) image "__libc_free" {freeSpec Rule with post := fun c => (freeSpec (policy c.E)).post c} := by
  intro limit
  refine ⟨65275 + mappedBudget,?_⟩
  intro c args m _ pre stack
  obtain ⟨rfl,rfl⟩ := pre.1.holds
  have ent := enter0 c.call.args c.call.mem stack
  refine ⟨_,ent,?_⟩
  apply CallsBudgetAt.of_entry
  intro K L tid entry α obs acc
  rcases public_cases (Rule := Rule) pre with ⟨o,run,post⟩ | ⟨g,s,mi,H,v,z,ptr,nz,path,ready⟩
  · have empty : HeapTrace c.call.mem.current (policy c.E) [] := ⟨post.1.replies,fun _ h => by cases h⟩
    have seg := ProvableZdr.Llama2c.Musl.Mman.tail_returned (S := freeSpec (policy c.E)) (rs := []) (s := stack) (acc := acc) (L := L)
      (tid := tid) (obs := obs) run rfl (fun hi => hi.enterFn (enter0 c.call.args c.call.mem [])) ⟨empty,post.2⟩ (post_expiry (policy c.E) c [])
    simp only [callsObserved,List.flatMap_nil,List.append_nil] at seg
    exact seg.mono (by omega)
  · obtain ⟨w,errno,site,ax⟩ := errno_call pre.1 ready
    obtain ⟨n,small,steps⟩ := path.trans errno
    have under : StepsN image n (blk 0 Fn.__libc_free.b0 c.call.args c.call.mem stack) (blk 34 Fn.__libc_free.b34 w _ stack) := steps.append stack
    exact (CallsInvariant.steps (fun loc => loc.enterFn ent) under
      (mapped_segment_of_site pre.1 ptr (cover c pre.2.2) site nz ax entry obs acc stack)).mono (Nat.add_le_add_right small _)

/-- Every execution of musl's public free returns the heap specified by freeSpec. -/
theorem free_satisfies (Rule : KernelState × Decision → Prop) : SatisfiesCalls image "__libc_free" (freeSpec Rule) :=
  free_with_rule Rule (fun _ => Rule) (fun _ rule a h => rule a h.1)

theorem free_satisfies_sites (Rule : KernelState × Decision → Prop) :
    SatisfiesCalls image "__libc_free" (freeSiteSpec Rule) :=
  free_with_rule Rule (fun E => siteRule E Rule) (fun _ rule _ h => coverSiteRule rule h)

end ProvableZdr.Mallocng.Free
