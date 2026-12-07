import ProvableZdr.Mallocng.Free.Contract
import ProvableZdr.Mallocng.ScratchDepth.FreeReturn

/-! The every-reply public contract for the release binary's mallocng free. -/

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Call Regs StepsLe)
open ProvableZdr.Llama2c.Musl.Mman.Unmap

private theorem mapped_segment_pages {c g s mi H v m Rule} (hp : HeapPre c c.call.args c.call.mem freeScratch none)
    (mapped : g.maplen ≠ 0) (ptr : s.ptr = word c.call.args 7) (rule : HeapRuleAt c.call.mem.current Rule)
    (ready : Released c g s mi H v m) (nz : mi.2 ≠ 0) (ax : word v 0 = errnoAddr c.tp)
    {K : Knows} {L : Lifting image K} {tid : Tid} (entry : CallsTaskEntry c.call.mem tid)
    {α : Type} (obs : KernelState → Decision → List α) (acc : List α) (stack : List (Frame KernelData)) :
    CallsSegment L tid obs (CallsEnd image (mappedFreePagesSpec Rule) c stack tid obs acc) mappedBudget acc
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
    obtain ⟨tag,final,ex,good⟩ := mapped_return_pages site hp mapped ptr rule post
    rw [fn,frames]
    refine ⟨_,ret_call_next image "__libc_free" 35 _ stack o _ (Fn.__libc_free.b35 place___libc_free)
      (by rw [tag]; simp [Frame.accepts]) func_free rfl,?_⟩
    exact ProvableZdr.Llama2c.Musl.Mman.tail_returned (S := mappedFreePagesSpec Rule) (acc := acc) (rs := rs)
      ex rfl (fun hi => hi "__libc_free" _ 35 _ func_free rfl) good (mappedFreePages_expiry Rule c rs)
  · intro _ _ _ h; exact h.elim

/-- Every accepted reply to a mapped-object free respects the 112-byte stack window. -/
theorem libc_free_mapped_pages (Rule : KernelState × Decision → Prop) : SatisfiesCalls image "__libc_free" (mappedFreePagesSpec Rule) := by
  intro limit
  refine ⟨65275 + mappedBudget,?_⟩
  intro c args m _ pre stack
  obtain ⟨rfl,rfl⟩ := pre.1.holds
  have ent := enter0 c.call.args c.call.mem stack
  refine ⟨_,ent,?_⟩
  apply CallsBudgetAt.of_entry
  intro K L tid entry α obs acc
  rcases mapped_free_cases_pages pre with ⟨o,run,post⟩ | ⟨g,s,mi,H,v,z,mapped,ptr,nz,path,ready⟩
  · have seg := ProvableZdr.Llama2c.Musl.Mman.tail_returned (S := mappedFreePagesSpec Rule) (rs := []) (s := stack) (acc := acc) (L := L)
      (tid := tid) (obs := obs) run rfl (fun hi => hi.enterFn (enter0 c.call.args c.call.mem [])) post (mappedFreePages_expiry Rule c [])
    simp only [callsObserved,List.flatMap_nil,List.append_nil] at seg
    exact seg.mono (by omega)
  · obtain ⟨w,errno,site,ax⟩ := errno_call pre.1 ready
    obtain ⟨n,small,steps⟩ := path.trans errno
    have under : StepsN image n (blk 0 Fn.__libc_free.b0 c.call.args c.call.mem stack) (blk 34 Fn.__libc_free.b34 w _ stack) := steps.append stack
    exact (CallsInvariant.steps (fun loc => loc.enterFn ent) under
      (mapped_segment_pages pre.1 mapped ptr pre.2.2 site nz ax entry obs acc stack)).mono (Nat.add_le_add_right small _)


theorem forget_free_pages {f rule} (strong : SatisfiesCalls image f (mappedFreePagesSpec rule)) :
    SatisfiesCalls image f (mappedFreeSpec rule) := by
  intro limit
  obtain ⟨n,run⟩ := strong limit
  refine ⟨n,?_⟩
  intro c args m small pre stack
  obtain ⟨t,entered,body⟩ := run c args m small pre stack
  refine ⟨t,entered,fun K L tid cur alone α obs acc => ?_⟩
  apply ProvableZdr.Llama2c.Calls.mapEnd (body K L tid cur alone α obs acc)
  intro observed u last
  rcases last.returnOrStop with ⟨o,rs,ret,post,log⟩ | stop
  · exact CallsEnd.of_returnThread ret post.1 log
  · exact .inr stop

theorem libc_free_mapped_scratch_le (Rule : KernelState × Decision → Prop) : SatisfiesCalls image "__libc_free" (mappedFreeSpec Rule) :=
  forget_free_pages (libc_free_mapped_pages Rule)

end ProvableZdr.Mallocng.Free
