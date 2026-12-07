import ProvableZdr.Mallocng.ScratchDepth.FileOwnerRoutes

namespace ProvableZdr.Mallocng.ScratchDepth
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word)
open Malloc Malloc.Public

private theorem mapped_footer {c s rs t rule} (hp : HeapPre c c.call.args c.call.mem)
    (allowed : HeapRuleAt c.call.mem.current rule) (foot : MappedFooter c s rs t)
    {K : Knows} {L : Lifting image K} {tid : Tid} {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) :
    CallsSegment L tid obs (CallsEnd image (firstFileSpec rule) c s tid obs acc)
      272 (acc ++ callsObserved obs rs) t := by
  cases foot with
  | failed state frame reps =>
    obtain ⟨o,run,post⟩ := null_owner_post (need := True) hp state frame (.of_replies allowed (fun r hr => (reps r hr).1))
    exact (ProvableZdr.Llama2c.Musl.Mman.tail_returned (S := firstFileSpec rule) run rfl
      (fun hi => hi "__libc_malloc_impl" _ 23 _ func_malloc rfl) post (ownerPost_expiry 720 True rule c rs)).mono (by decide)
  | selected state frame reps mapped =>
    obtain ⟨o,run,post⟩ := selected_owner_post (by decide) (by decide) hp state frame (.of_replies allowed (fun r hr => (reps r hr).1))
    exact ProvableZdr.Llama2c.Musl.Mman.tail_returned (S := firstFileSpec rule) run rfl
      (fun hi => hi "__libc_malloc_impl" _ 48 _ func_malloc rfl) (post.requireMapped mapped) (ownerPost_expiry 720 True rule c rs)

/-- At the exported entry, a first 1,264-byte allocation either returns null or installs a
    live user slot in a directly mapped group. Both outcomes retain the 720-byte frame. -/
theorem firstFile_satisfies (rule : KernelState × Decision → Prop) :
    SatisfiesCalls image "malloc" (firstFileSpec rule) := by
  apply public_malloc_with_receipt (depth := 720) (eligible := fun H n => n = 1264 ∧ H.metas = [])
    (result := fun E J H n o => (word o.values 0 = 0 ∧ H.allocs = J.allocs) ∨
      NewAlloc E o.store J H (word o.values 0) n ∧ (True → MappedOwner H (word o.values 0)))
  change SatisfiesCalls image "__libc_malloc_impl" (firstFileSpec rule)
  have metas := refined (refined AM.am_satisfies_sites amDF) am_frame
  obtain ⟨a,slot⟩ := firstFile_routes publicMetaRoom.slot metas
  intro limit
  refine ⟨256+a+272,?_⟩
  intro c args m _ pre s
  obtain ⟨rfl,rfl⟩ := pre.1.holds
  refine ⟨_,enter c s,?_⟩
  apply CallsBudgetAt.of_entry
  intro K L tid task α obs acc
  have size := pre.2.1.1
  change request c = 1264 at size
  rcases entry_cases_with_origin (depth := 720) (Rule := rule) (by decide) (by decide) pre.1 promote with
    ⟨_,_,large | nonempty,_⟩ | ⟨t,⟨n,hn,steps⟩,dedicated | play⟩
  · rw [size] at large
    exact False.elim ((by decide : ¬ requestMax < 1264) large)
  · exact False.elim (nonempty pre.2.1.2)
  · cases dedicated with
    | entry large _ _ _ => rw [size] at large; exact False.elim ((by decide : ¬ mmapThreshold ≤ 1264) large)
  · cases play with
    | entry small chosen regs =>
      have tail := slot pre.1 (L := L) (s := s) (.entry small chosen regs) task obs acc _ 272 (by
        intro zs u finish
        rcases finish with done | wrong
        · exact mapped_footer pre.1 pre.2.2 done obs acc
        · exact False.elim (wrong pre.2.1))
      simp only [callsObserved,List.flatMap_nil,List.append_nil] at tail
      exact (CallsInvariant.steps (fun hi => hi.enterFn (enter c s)) (steps.append s) tail).mono (by omega)

/-- The caller can use this same heap for its receipt and its later FILE free. -/
theorem firstFile_mappedAllocation {c o rs rule} (post : (firstFileSpec rule).post c o rs)
    (success : word o.values 0 ≠ 0) :
    ∃ H, HeapPost c o H 720 ∧ NewAlloc c.E o.store c.H H (word o.values 0) (request c) ∧
      ∀ d : HeapCall, d.H = H → Free.MappedAllocation d (word o.values 0) := by
  obtain ⟨trace,H,body,bytes,result⟩ := post
  rcases result with fail | ⟨fresh,owner⟩
  · exact False.elim (success fail.1)
  · exact ⟨H,body,fresh,(owner trivial).forFree⟩

end ProvableZdr.Mallocng.ScratchDepth
