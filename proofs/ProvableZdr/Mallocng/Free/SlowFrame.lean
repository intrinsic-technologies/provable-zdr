import ProvableZdr.Mallocng.Free.Fast
import ProvableZdr.Mallocng.Free.Nested

/-! Frame the recursive release's context, metadata and stack writes against the outer activation. -/

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call Range NumDisjoint KeptBytes)

def DeepWrite (c : HeapCall) (g : Meta) (w : Range) :=
  Within w (childStack c.call g) ∨ Within w (ctxAddr,ctxSize) ∨ MetaWrite c.H w

theorem struct_metaWrite {E H a} (wf : HeapWF E H) (ha : a ∈ H.metaAddrs ++ H.freeAddrs) :
    MetaWrite H (a,metaBytes) := by
  obtain ⟨r,hr,kind,sub,_⟩ := wf.layout.struct_within ha
  refine ⟨⟨r,hr,by rw [kind]; rfl,sub⟩, ?_⟩
  intro x hx
  obtain ⟨s,hs,⟨o,group⟩,lo,hi⟩ := wf.allocsGroup x hx
  have ne : s ≠ r := by intro eq; subst s; rw [kind] at group; cases group
  exact NumDisjoint.within (show Within x s.range from ⟨lo,hi⟩) sub (wf.layout.regions_disjoint hs hr ne)

theorem group_metaWrite {E H g} (wf : HeapWF E H) (hm : g ∈ H.metas) : MetaWrite H (g.group,8) := by
  obtain ⟨r,hr,⟨o,kind⟩,sub,_⟩ := Ntf.group_region wf.layout hm
  exact ⟨⟨r,hr,by rw [kind]; rfl,sub⟩,fun a ha => wf.allocsApart a ha ⟨g.group,8,g.addr⟩
    (HeapState.mem_fields_group hm (by simp [HeapState.groupFieldsOf]))⟩

theorem foot_deep {c : HeapCall} {g w} (wf : HeapWF c.E c.H) (hw : w ∈ c.H.footprint) : DeepWrite c g w := by
  unfold HeapState.footprint at hw
  simp only [List.mem_cons,List.mem_append,List.mem_map] at hw
  rcases hw with (rfl | ⟨a,ha,rfl⟩) | ⟨y,hy,rfl⟩
  · exact .inr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)
  · exact .inr (.inr (struct_metaWrite wf (List.mem_append.mpr ha)))
  · exact .inr (.inr (group_metaWrite wf hy))

theorem child_range {c : HeapCall} (pre : HeapPre c c.call.args c.call.mem freeScratch none) (g : Meta) :
    (childStack c.call g).1.toNat = (childSP c.call).toNat - childDepth g ∧
    (childStack c.call g).1.toNat + (childStack c.call g).2 = c.call.rsp.toNat - 40 := by
  have low := pre.stack.1
  have cover := freeScratch_covers g.sc
  have cap : childDepth g ≤ 32 * (64 - g.sc) + 64 := (ntfScratch_bounds g).2
  have a : (childSP c.call).toNat = c.call.rsp.toNat - 48 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans (by decide : 48 ≤ freeScratch) low)
  have fits : childDepth g ≤ (childSP c.call).toNat := by rw [a]; omega
  have b := ProvableZdr.Llama2c.rsp_sub_toNat fits
  exact ⟨b, by change (childSP c.call - BitVec.ofNat 64 (childDepth g)).toNat + (childDepth g + 8) = _
               rw [b,a]; omega⟩

theorem push_deep {c : HeapCall} (pre : HeapPre c c.call.args c.call.mem freeScratch none) (g : Meta) :
    DeepWrite c g (childSP c.call,8) := by
  have a : (childSP c.call).toNat = c.call.rsp.toNat - 48 :=
    ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans (by decide : 48 ≤ freeScratch) pre.stack.1)
  have h := child_range pre g
  exact .inl ⟨h.1 ▸ Nat.sub_le _ _, by have := pre.stack.1; simp only; rw [h.2,a]; unfold freeScratch at *; omega⟩

theorem deep_pure {c : HeapCall} {w g} (pre : HeapPre c c.call.args c.call.mem freeScratch none)
    (h : DeepWrite c g w) : PureWrite c w := by
  rcases h with sub | ctx | field
  · exact .inl (sub.trans (child_inside pre g))
  · exact .inr (.inl ctx)
  · exact .inr (.inr field)

theorem deep_saved {c : HeapCall} {w g k} (pre : HeapPre c c.call.args c.call.mem freeScratch none)
    (bound : BoundaryApart c) (hk : k ∈ [0,8,16,24,32]) (h : DeepWrite c g w) :
    w.1.toNat + w.2 ≤ Memory.userLimit ∧ NumDisjoint (stackWord c.call k,8) w := by
  refine ⟨(pure_writable pre (deep_pure pre h)).1, ?_⟩
  rcases h with sub | ctx | field
  · apply Or.inr
    have end_ := (child_range pre g).2
    have le : k ≤ 32 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
      omega
    have ksp := ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans le (Nat.le_trans (by decide : 32 ≤ freeScratch) pre.stack.1))
    have := sub.2; change _ ≤ (c.call.rsp - BitVec.ofNat 64 k).toNat; rw [ksp]; omega
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rest
    · simp [stackWord]; exact NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ ctx bound.returnCtx
    have inside : Within (stackWord c.call k,8) (scratchBase c freeScratch,freeScratch) := by
      rcases rest with rfl | rfl | rfl | rfl <;> exact stack_within pre (by decide) (by decide)
    exact NumDisjoint.within inside ctx (pre.scratchApart _ (by simp [scratch])).1
  · exact (meta_keeps_saved pre bound hk field).2

end ProvableZdr.Mallocng.Free
