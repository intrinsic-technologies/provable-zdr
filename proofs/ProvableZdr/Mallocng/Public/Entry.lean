import ProvableZdr.Mallocng.Public.Paths

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word StepsLe ExecWithin savedControls)
open AllocSlot (saved)

theorem enter (c : HeapCall) (s : Frames) :
    Thread.enterFn image "__libc_malloc_impl" c.call.args c.call.mem s =
      some (blk 0 Fn.__libc_malloc_impl.b0 c.call.args c.call.mem s) := by
  rw [Thread.enterFn_of_func func_malloc]; rfl

/-- From the real function entry to the two allocation calls or a complete pure return. -/
theorem entry_cases_with_origin {depth : Nat} (lower : 80 ≤ depth) (upper : depth ≤ stackScratch) {c Rule} (hp : HeapPre c c.call.args c.call.mem)
    (promote : Promote) :
    (∃ o, ExecWithin image 560 (blk 0 Fn.__libc_malloc_impl.b0 c.call.args c.call.mem []) o ∧
      (requestMax < request c ∨ c.H.metas ≠ []) ∧ (ScratchDepth.mallocSpecAt depth Rule).post c o []) ∨
    ∃ t, StepsLe image 256 (blk 0 Fn.__libc_malloc_impl.b0 c.call.args c.call.mem []) t ∧
      (Dedicated c [] [] t ∨ SlotCall c [] [] t) := by
  by_cases big : requestMax < request c
  · obtain ⟨o,run,post⟩ := oversize_post_at_depth (Rule:=Rule) lower upper hp big
    exact .inl ⟨o,run.mono (by decide),.inl big,post⟩
  obtain ⟨u,start,sp,ku⟩ := malloc_entry c.call [] (stack_words hp 6 (by decide))
  rw [ite_eq_right big] at start
  obtain ⟨v,j,bp,kv⟩ := b1_dispatch u (saved c.call) []
  have arg : word u 7=word c.call.args 7 := congrArg (Value.get 64) (ku 7 (by decide) (by decide) (by decide) (by decide))
  have arg' : word v 7=word c.call.args 7 := (congrArg (Value.get 64) (kv 7 (by decide) (by decide) (by decide) (by decide))).trans arg
  have regs : PublicRegs c v := ⟨bp.trans arg,(congrArg (Value.get 64) (kv 4 (by decide) (by decide) (by decide) (by decide))).trans sp,
    by unfold savedControls; rw [kv,kv,ku,ku] <;> decide,
    (kv 22 (by decide) (by decide) (by decide) (by decide)).trans (ku 22 (by decide) (by decide) (by decide) (by decide))⟩
  rw [arg] at j
  have first := (StepsLe.blockAt (n:=24) func_malloc start (by decide)).trans (StepsLe.blockAt (n:=8) func_malloc j (by decide))
  by_cases large : mmapThreshold ≤ request c
  · rw [ite_eq_left large] at first
    exact .inr ⟨_,first.mono (by decide),.inl (.entry large (by omega) arg' regs)⟩
  rw [ite_eq_right large] at first
  have small := Nat.lt_of_not_ge large
  by_cases fast : BaseAvailable c
  · obtain ⟨g,member,cls,head,nz⟩ := fast
    obtain ⟨o,run,post⟩ := ordinary_nonempty_post_at_depth (Rule:=Rule) lower upper hp small member cls head nz
    exact .inl ⟨o,run.mono (by decide),.inr (fun empty => by simp [empty] at member),post⟩
  obtain ⟨t,k,site⟩ := class_site promote hp regs arg' small fast
  have path := first.trans k
  cases site with
  | slow sc w chosen ready => exact .inr ⟨_,path.mono (by decide),.inr (.entry small chosen ready)⟩
  | head g w member chosen ready ptr =>
    by_cases z : g.avail=0
    · obtain ⟨a,step,keeps⟩ := zero_mask hp member ready ptr z
      exact .inr ⟨_,(path.trans step).mono (by decide),.inr (.entry small chosen keeps)⟩
    · obtain ⟨o,tail,post⟩ := chosen_fast_post_at_depth (Rule:=Rule) lower upper hp w member chosen small z ptr ready.lock
        ready.req ready.sp ready.ctl ready.df
      exact .inl ⟨o,(path.exec tail).mono (by decide),.inr (fun empty => by simp [empty] at member),post⟩

theorem entry_cases_at_depth {depth : Nat} (lower : 80 ≤ depth) (upper : depth ≤ stackScratch) {c Rule} (hp : HeapPre c c.call.args c.call.mem)
    (promote : Promote) :
    (∃ o, ExecWithin image 560 (blk 0 Fn.__libc_malloc_impl.b0 c.call.args c.call.mem []) o ∧
      (ScratchDepth.mallocSpecAt depth Rule).post c o []) ∨
    ∃ t, StepsLe image 256 (blk 0 Fn.__libc_malloc_impl.b0 c.call.args c.call.mem []) t ∧
      (Dedicated c [] [] t ∨ SlotCall c [] [] t) := by
  exact (entry_cases_with_origin (Rule := Rule) lower upper hp promote).imp_left fun ⟨o,run,_,post⟩ => ⟨o,run,post⟩

theorem entry_cases {c Rule} (hp : HeapPre c c.call.args c.call.mem)
    (promote : Promote) :
    (∃ o, ExecWithin image 560 (blk 0 Fn.__libc_malloc_impl.b0 c.call.args c.call.mem []) o ∧
      (mallocSpec Rule).post c o []) ∨
    ∃ t, StepsLe image 256 (blk 0 Fn.__libc_malloc_impl.b0 c.call.args c.call.mem []) t ∧
      (Dedicated c [] [] t ∨ SlotCall c [] [] t) :=
  entry_cases_at_depth (by decide : 80 ≤ stackScratch) (Nat.le_refl _) hp promote

theorem satisfies_of_edges_with_rule {depth d a : Nat} (lower : 80 ≤ depth) (upper : depth ≤ stackScratch) (promote : Promote)
    (dedicated : Edge Dedicated (FooterAt depth) d) (slot : Edge SlotCall (FooterAt depth) a)
    (Rule : KernelState × Decision → Prop) (policy : HeapEnv → KernelState × Decision → Prop)
    (cover : ∀ c : HeapCall, HeapRuleAt c.call.mem.current Rule →
      ∀ r, SiteReply c.E c.call.mem.current r → policy c.E r) :
    SatisfiesCalls (mayFault := false) image "__libc_malloc_impl"
      {ScratchDepth.mallocTightSpec depth Rule with post := fun c => (ScratchDepth.mallocSpecAt depth (policy c.E)).post c} := by
  intro limit
  refine ⟨560+256+(d+a)+272,?_⟩
  intro c args m _ pre s
  obtain ⟨rfl,rfl⟩ := pre.1.holds
  refine ⟨_,enter c s,?_⟩
  apply CallsBudgetAt.of_entry
  intro K L tid task α obs acc
  rcases entry_cases_at_depth (Rule:=policy c.E) lower upper pre.1 promote with ⟨o,run,post⟩ | ⟨t,path,case⟩
  · have tail := ProvableZdr.Llama2c.Musl.Mman.tail_returned (S:=ScratchDepth.mallocTightSpec depth (policy c.E)) (L:=L) (s:=s) (tid:=tid) (obs:=obs) (acc:=acc)
        run rfl (fun hi => hi.enterFn (enter c [])) post (ScratchDepth.malloc_expiry_at_depth depth (policy c.E) c [])
    simp only [callsObserved,List.flatMap_nil,List.append_nil] at tail
    exact tail.mono (by omega)
  · obtain ⟨n,hn,steps⟩ := path
    rcases case with h | h
    · cases h with
      | entry large bounded arg regs =>
        have tail := dedicated pre.1 (L:=L) (s:=s) (.entry large bounded arg regs) task obs acc _ 272
          (fun _ _ e => footer_game_of_sites lower upper pre.1 (cover c pre.2) e obs acc)
        simp only [callsObserved,List.flatMap_nil,List.append_nil] at tail
        exact (CallsInvariant.steps (fun hi => hi.enterFn (enter c s)) (steps.append s) tail).mono (by omega)
    · cases h with
      | entry small chosen regs =>
        have tail := slot pre.1 (L:=L) (s:=s) (.entry small chosen regs) task obs acc _ 272
          (fun _ _ e => footer_game_of_sites lower upper pre.1 (cover c pre.2) e obs acc)
        simp only [callsObserved,List.flatMap_nil,List.append_nil] at tail
        exact (CallsInvariant.steps (fun hi => hi.enterFn (enter c s)) (steps.append s) tail).mono (by omega)

theorem satisfies_of_edges_at_depth {depth d a : Nat} (lower : 80 ≤ depth) (upper : depth ≤ stackScratch) (promote : Promote)
    (dedicated : Edge Dedicated (FooterAt depth) d) (slot : Edge SlotCall (FooterAt depth) a)
    (Rule : KernelState × Decision → Prop) : SatisfiesCalls image "__libc_malloc_impl" (ScratchDepth.mallocTightSpec depth Rule) :=
  satisfies_of_edges_with_rule lower upper promote dedicated slot Rule (fun _ => Rule) (fun _ rule r h => rule r h.1)

private theorem widenFooter {P n} (edge : Edge P Footer n) : Edge P (FooterAt stackScratch) n := by
  intro c s rs t hp start K L tid task α obs acc dest b next
  apply edge hp start task obs acc dest b
  intro zs u final
  cases final with
  | failed state replies => exact next _ _ (.failed state state.frame replies)
  | selected state replies => exact next _ _ (.selected state state.frame replies)

theorem satisfies_of_edges {d a : Nat} (promote : Promote)
    (dedicated : Edge Dedicated Footer d) (slot : Edge SlotCall Footer a)
    (Rule : KernelState × Decision → Prop) : SatisfiesCalls image "__libc_malloc_impl" (mallocSpec Rule) := by
  exact satisfies_of_edges_at_depth (by decide) (Nat.le_refl _) promote (widenFooter dedicated) (widenFooter slot) Rule

theorem satisfies_of_edges_sites {d a : Nat} (promote : Promote)
    (dedicated : Edge Dedicated Footer d) (slot : Edge SlotCall Footer a)
    (Rule : KernelState × Decision → Prop) : SatisfiesCalls image "__libc_malloc_impl" (mallocSiteSpec Rule) := by
  exact satisfies_of_edges_with_rule (by decide) (Nat.le_refl _) promote (widenFooter dedicated) (widenFooter slot)
    Rule (fun E => siteRule E Rule) (fun _ rule _ h => coverSiteRule rule h)

end ProvableZdr.Mallocng.Malloc.Public
