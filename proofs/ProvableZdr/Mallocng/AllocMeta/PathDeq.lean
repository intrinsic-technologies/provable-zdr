import ProvableZdr.Mallocng.AllocMeta.Paths
import ProvableZdr.Mallocng.AllocMeta.Dequeue

/-!
# `alloc_meta`'s path (ii): the head of the free-meta ring

From block 2 (`free_meta_head ≠ 0`): a ring of one empties (b46), a longer ring is unlinked
(b3, b45); then the meta's links are cleared (b4) and it is returned (b5). The heap after is
`dequeueFree H₁` (`HeapWF.dequeueFree`, `HeapMem.dequeueOne`, `HeapMem.dequeueTwo`).
-/

namespace ProvableZdr.Mallocng.AM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Regs AllInjective NumDisjoint ExecWithin ExecWithin.step KeptBytes load_store_apart)

/-- A free meta's struct is a pure write of the path. -/
theorem struct_pure {c : HeapCall} {H₁ : HeapState} {v : Regs} {z : KernelData} (mid : AmMid c H₁ v z)
    {a : BitVec 64} (ha : a ∈ H₁.metaAddrs ++ H₁.freeAddrs) {o n : Nat} (hon : o + n ≤ metaBytes) :
    PureWrite c (a + BitVec.ofNat 64 o, n) := by
  obtain ⟨_, metas, frees, _, _, _, _⟩ := mid.same
  have member : a ∈ c.H.metaAddrs ++ c.H.freeAddrs := by
    simpa only [HeapState.metaAddrs,HeapState.freeAddrs,metas,frees] using ha
  have low := mid.wf.layout.struct_low ha
  have off : (a + BitVec.ofNat 64 o).toNat = a.toNat + o :=
    toNat_add_small (by unfold Memory.userLimit at low; unfold metaBytes at low hon; omega)
  refine .inr ⟨a,member,?_,?_⟩
  all_goals dsimp only; rw [off]; omega


theorem add_zero' (a : BitVec 64) : a + BitVec.ofNat 64 0 = a := by simp

/-- **Path (ii)**: from block 2 with `free_meta_head ≠ 0`, the head of the free-meta ring,
returned. -/
theorem dequeue_path {c : HeapCall} (pre : AmPre c c.call.args c.call.mem) {H₁ : HeapState}
    {v : Regs} {z : KernelData} (mid : AmMid c H₁ v z) (h3 : word v 3 = H₁.freeHead)
    (hne : H₁.frees ≠ []) :
    ∃ o, ExecWithin image 40 (blk 2 Fn.__malloc_alloc_meta.b2 v z []) o ∧
      AmHeapPost c o (dequeueFree H₁) := by
  obtain ⟨sA, sM, sF, sR, sS, sReg, sB⟩ := mid.same
  have hm := mid.mem
  have hwf := mid.wf
  have hl := hwf.layout
  have code := pre.code
  obtain ⟨f, tl, hfr⟩ : ∃ f tl, H₁.frees = f :: tl := by
    cases h : H₁.frees with
    | nil => exact absurd h hne
    | cons f tl => exact ⟨f, tl, rfl⟩
  have hfF : f.addr ∈ H₁.freeAddrs := by unfold HeapState.freeAddrs; rw [hfr]; exact List.mem_cons_self
  have hfA : f.addr ∈ H₁.metaAddrs ++ H₁.freeAddrs := List.mem_append_right _ hfF
  have hhead : H₁.freeHead = f.addr := by unfold HeapState.freeHead HeapState.freeAddrs; rw [hfr]; rfl
  rw [hhead] at h3
  have hnd : (H₁.metaAddrs ++ H₁.freeAddrs).Nodup := hwf.metasNodup
  -- the head's two words
  have fp : (⟨f.addr, 8, f.prev⟩ : Field).Holds z := hm.fields _ (by
    unfold HeapState.fields HeapState.freeMetaFields; simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.2 ⟨f, by rw [hfr]; exact List.mem_cons_self, by
      simp [HeapState.freeFieldsOf]⟩)))))
  have fn : (⟨f.addr + 8, 8, f.next⟩ : Field).Holds z := hm.fields _ (by
    unfold HeapState.fields HeapState.freeMetaFields; simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.2 ⟨f, by rw [hfr]; exact List.mem_cons_self, by
      simp [HeapState.freeFieldsOf]⟩)))))
  have lp : memLoad z f.addr 64 = f.prev := fp.2.trans (BitVec.setWidth_eq _)
  have ln : memLoad z (f.addr + 8) 64 = f.next := fn.2.trans (BitVec.setWidth_eq _)
  have l16 : memLoad z (ctxAddr + BitVec.ofNat 64 16) 64 = f.addr := by
    rw [← hhead]; exact ctx_load hm (by simp [HeapState.ctxFields])
  obtain ⟨rdF, wrF⟩ := HeapInv.struct_writable hl hm hfA
  have lowF := hl.struct_low hfA
  unfold metaBytes at lowF
  have wF16 : Writable image.code z f.addr 16 := by
    rw [← code]; exact wrF.sub (Nat.le_refl _) (by unfold metaBytes; omega)
  have w16 : Writable image.code z (ctxAddr + BitVec.ofNat 64 16) 8 := by
    rw [← code]; exact (ctx_rw hm (by decide)).2
  have fne0 : f.addr ≠ 0 := hl.meta_ne_zero hfA
  -- the relation, common to both shapes
  have hDq := dequeueFree_eq H₁
  have hreg : (dequeueFree H₁).regions = H₁.regions := by rw [hDq]
  have hbase : (dequeueFree H₁).dataBase = H₁.dataBase := by rw [hDq]
  have fnotM : f.addr ∉ H₁.metaAddrs := fun h => (List.nodup_append.1 hnd).2.2 _ h _ hfF rfl
  have hfnd : H₁.freeAddrs.Nodup := (List.nodup_append.1 hnd).2.1
  have rel : AmRel c.H (dequeueFree H₁) f.addr := by
    refine ⟨by rw [hDq]; exact sM, by rw [hDq]; exact sS, by rw [hDq]; exact sR,
      by rw [hDq]; exact mid.init, fun g hg _ => by rw [hreg, sReg] at hg; exact hg,
      fun g hg _ => by rw [hreg, sReg]; exact hg, .inr ⟨fne0, ?_, ?_⟩, fun _ => ⟨?_, ?_, ?_⟩,
      dequeueFree_holds sA (Nat.le_of_eq mid.availCount) (by
        unfold HeapState.freeAddrs at hfF ⊢; rwa [← sF])⟩
    · rw [← hhead]; unfold HeapState.freeHead HeapState.freeAddrs; rw [sF]
    · rw [freeAddrs_dequeueFree]; unfold HeapState.freeAddrs; rw [sF]
    · rw [hDq]; exact hl.areaSlot_of_issued hfA
    · rw [hDq]; exact hwf.issued _ hfA
    · rw [hDq]
      show f.addr ∉ H₁.metaAddrs ++ (dequeueFree H₁).freeAddrs
      rw [freeAddrs_dequeueFree]
      intro h
      rcases List.mem_append.1 h with h | h
      · exact fnotM h
      · have e : H₁.freeAddrs = f.addr :: tl.map (·.addr) := by
          unfold HeapState.freeAddrs; rw [hfr]; rfl
        rw [e] at h hfnd
        exact (List.nodup_cons.1 hfnd).1 h
  -- block 2
  obtain ⟨v₁, st2, e0₁, k₁⟩ := b2_step v z [] (by rw [h3]; exact fn.1)
  rw [h3, ln] at st2
  rw [h3, ln] at e0₁
  cases tl with
  | nil =>
    -- a ring of one: `next` is the head itself
    have hlk := hwf.freeLinked 0 (by rw [hfr]; simp)
    have hnx : f.next = f.addr := by
      have := hlk.2
      simp only [hfr, List.length_singleton, List.getElem_cons_zero] at this
      rw [this]; unfold HeapState.freeAddrs; rw [hfr]; rfl
    rw [if_pos hnx.symm] at st2
    obtain ⟨v₂, st46, k₂⟩ := b46_step v₁ z [] w16
    have e3₂ : word v₂ 3 = f.addr := by
      rw [show word v₂ 3 = word v₁ 3 from congrArg (Value.get 64) (k₂ 3 (by decide)),
        show word v₁ 3 = word v 3 from congrArg (Value.get 64) (k₁ 3 (by decide) (by decide) (by decide)), h3]
    obtain ⟨v₃, st4, k₃⟩ := b4_step v₂ (memStore z (ctxAddr + BitVec.ofNat 64 16) (0 : BitVec 64)) []
      (by rw [e3₂]; exact wF16.memStore _ _)
    rw [e3₂] at st4
    have kb := (KeptBytes.store z (ctxAddr + BitVec.ofNat 64 16) (0 : BitVec 64)).trans
      (KeptBytes.store _ f.addr (0 : BitVec 128))
    obtain ⟨o, ex5, post⟩ := finish_pure pre mid kb (fun w hw => by
        simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact .inl (within_ctx (by decide))
        · have := struct_pure mid hfA (o := 0) (n := 16) (by unfold metaBytes; omega)
          rwa [add_zero'] at this)
      (HeapWF.dequeueFree hwf) (HeapMem.dequeueOne hl hm mid.inj hfr) hreg hbase (by rw [hDq]) (by rw [hDq]) rel
      (fun _ => memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _ (wF16.memStore _ _))
      (by rw [k₃ 4 (by decide) (by decide), k₂ 4 (by decide), k₁ 4 (by decide) (by decide) (by decide)])
      (by rw [k₃ 13 (by decide) (by decide), k₂ 13 (by decide), k₁ 13 (by decide) (by decide) (by decide)])
      (by rw [k₃ 14 (by decide) (by decide), k₂ 14 (by decide), k₁ 14 (by decide) (by decide) (by decide)])
      (by rw [k₃ 15 (by decide) (by decide), k₂ 15 (by decide), k₁ 15 (by decide) (by decide) (by decide)])
      (by rw [k₃ 39 (by decide) (by decide), k₂ 39 (by decide), k₁ 39 (by decide) (by decide) (by decide)])
      (by rw [k₃ 53 (by decide) (by decide), k₂ 53 (by decide), k₁ 53 (by decide) (by decide) (by decide)])
      (by rw [show word v₃ 3 = word v₂ 3 from congrArg (Value.get 64) (k₃ 3 (by decide) (by decide)), e3₂])
    exact ⟨o, ((ExecWithin.step func_am (N := 8) (by decide) (by decide) st2
      (ExecWithin.step func_am (N := 8) (by decide) (by decide) st46
      (ExecWithin.step func_am (N := 8) (by decide) (by decide) st4 ex5)))).mono (by omega), post⟩
  | cons g rest =>
    obtain ⟨hng, hpF, hpf, hgf, -⟩ := head_links hl hwf.freeLinked hfr
    have hnF : f.next ∈ H₁.freeAddrs := by
      rw [hng]; unfold HeapState.freeAddrs; rw [hfr]; exact List.mem_cons_of_mem _ List.mem_cons_self
    have hpA : f.prev ∈ H₁.metaAddrs ++ H₁.freeAddrs := List.mem_append_right _ hpF
    have hnA : f.next ∈ H₁.metaAddrs ++ H₁.freeAddrs := List.mem_append_right _ hnF
    have hnf : f.next ≠ f.addr := hng ▸ hgf
    rw [if_neg (fun h => hnf h.symm)] at st2
    -- arithmetic and apartness
    have c0 := ctxAddr_toNat
    have lowP := hl.struct_low hpA
    have lowN := hl.struct_low hnA
    have cP := hl.struct_ctx hpA
    have cN := hl.struct_ctx hnA
    have cF := hl.struct_ctx hfA
    have dPF := hl.structs_disjoint hpA hfA hpf
    have dNF := hl.structs_disjoint hnA hfA hnf
    unfold metaBytes at lowP lowN cP cN cF dPF dNF
    simp only [NumDisjoint, c0, ctxSize] at cP cN cF dPF dNF
    have eP : (f.prev + 8).toNat = f.prev.toNat + 8 :=
      toNat_add_small (c := 8) (by unfold Memory.userLimit at *; omega)
    have eF : (f.addr + 8).toNat = f.addr.toNat + 8 :=
      toNat_add_small (c := 8) (by unfold Memory.userLimit at *; omega)
    have e16 : (ctxAddr + BitVec.ofNat 64 16).toNat = ctxAddr.toNat + 16 :=
      toNat_add_small (by rw [c0]; omega)
    obtain ⟨-, wP⟩ := HeapInv.struct_writable hl hm hpA
    obtain ⟨-, wN⟩ := HeapInv.struct_writable hl hm hnA
    have wP8 : Writable image.code z (f.prev + 8) 8 := by
      rw [← code]; exact wP.sub (by rw [eP]; omega) (by rw [eP]; unfold metaBytes; omega)
    have wN8 : Writable image.code z f.next 8 := by
      rw [← code]; exact wN.sub (Nat.le_refl _) (by unfold metaBytes; omega)
    have e3₁ : word v₁ 3 = f.addr := by
      rw [show word v₁ 3 = word v 3 from congrArg (Value.get 64) (k₁ 3 (by decide) (by decide) (by decide)), h3]
    -- block 3
    obtain ⟨v₂, st3, e2₂, k₂⟩ := b3_step v₁ z [] (by rw [e3₁]; exact fp.1)
      (by rw [e3₁, lp]; exact wP8) (by rw [e0₁]; exact wN8) (ctx_rw hm (by decide)).1
    let M₁ := memStore z (f.prev + 8) f.next
    let M₂ := memStore M₁ f.next f.prev
    have ld1 : memLoad M₁ f.addr 64 = f.prev := by
      rw [load_store_apart mid.inj rfl (by omega) (by rw [eP]; omega)
        (by simp only [NumDisjoint, eP]; omega), lp]
    have eD : deq2 z v₁ = M₂ := by
      simp only [deq2, deq1, e3₁, e0₁, lp]
      rw [ld1]
    rw [eD] at st3
    have s₁ : Memory.space M₁ = Memory.space z := space_memStore _ _ _
    have l16' : memLoad M₂ (ctxAddr + BitVec.ofNat 64 16) 64 = f.addr := by
      rw [load_store_apart mid.inj s₁ (by rw [e16, c0]; unfold Memory.userLimit; omega) (by omega)
          (by simp only [NumDisjoint, e16, c0]; omega),
        load_store_apart mid.inj rfl (by rw [e16, c0]; unfold Memory.userLimit; omega) (by rw [eP]; omega)
          (by simp only [NumDisjoint, e16, eP, c0]; omega), l16]
    rw [l16', e3₁, if_pos rfl] at st3
    -- block 45
    have e3₂ : word v₂ 3 = f.addr := by
      rw [show word v₂ 3 = word v₁ 3 from congrArg (Value.get 64) (k₂ 3 (by decide) (by decide) (by decide)), e3₁]
    have l8' : memLoad M₂ (f.addr + 8) 64 = f.next := by
      rw [load_store_apart mid.inj s₁ (by rw [eF]; omega) (by omega)
          (by simp only [NumDisjoint, eF]; omega),
        load_store_apart mid.inj rfl (by rw [eF]; omega) (by rw [eP]; omega)
          (by simp only [NumDisjoint, eF, eP]; omega), ln]
    obtain ⟨v₃, st45, e0₃, k₃⟩ := b45_step v₂ M₂ [] (by rw [e3₂]; exact (fn.1.memStore _ _).memStore _ _)
      ((w16.memStore _ _).memStore _ _)
    rw [e3₂, l8'] at st45
    -- block 4
    have e3₃ : word v₃ 3 = f.addr := by
      rw [show word v₃ 3 = word v₂ 3 from congrArg (Value.get 64) (k₃ 3 (by decide) (by decide)), e3₂]
    let M₃ := memStore M₂ (ctxAddr + BitVec.ofNat 64 16) f.next
    obtain ⟨v₄, st4, k₄⟩ := b4_step v₃ M₃ [] (by rw [e3₃]; exact ((wF16.memStore _ _).memStore _ _).memStore _ _)
    rw [e3₃] at st4
    have kb := (((KeptBytes.store z (f.prev + 8) f.next).trans (KeptBytes.store M₁ f.next f.prev)).trans
      (KeptBytes.store M₂ (ctxAddr + BitVec.ofNat 64 16) f.next)).trans (KeptBytes.store M₃ f.addr (0 : BitVec 128))
    have g4 (i : Nat) (hi : i < Reg.count) (h0 : i ≠ 0) (h2 : i ≠ 2) (h19 : i ≠ 19) (h23 : i ≠ 23) :
        v₄[i] = v[i] := by
      rw [k₄ i hi h23, k₃ i hi h0, k₂ i hi h2 h19, k₁ i hi h0 h19]
    obtain ⟨o, ex5, post⟩ := finish_pure pre mid kb (fun w hw => by
        simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with ((rfl | rfl) | rfl) | rfl
        · exact struct_pure mid hpA (o := 8) (n := 8) (by unfold metaBytes; omega)
        · have := struct_pure mid hnA (o := 0) (n := 8) (by unfold metaBytes; omega)
          rwa [add_zero'] at this
        · exact .inl (within_ctx (by decide))
        · have := struct_pure mid hfA (o := 0) (n := 16) (by unfold metaBytes; omega)
          rwa [add_zero'] at this)
      (HeapWF.dequeueFree hwf) (HeapMem.dequeueTwo hl hm mid.inj hwf.freeLinked hfr) hreg hbase (by rw [hDq]) (by rw [hDq]) rel
      (fun _ => memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _
        (((wF16.memStore _ _).memStore _ _).memStore _ _))
      (g4 4 (by decide) (by decide) (by decide) (by decide) (by decide))
      (g4 13 (by decide) (by decide) (by decide) (by decide) (by decide))
      (g4 14 (by decide) (by decide) (by decide) (by decide) (by decide))
      (g4 15 (by decide) (by decide) (by decide) (by decide) (by decide))
      (g4 39 (by decide) (by decide) (by decide) (by decide) (by decide))
      (g4 53 (by decide) (by decide) (by decide) (by decide) (by decide))
      (by rw [show word v₄ 3 = word v 3 from congrArg (Value.get 64)
        (g4 3 (by decide) (by decide) (by decide) (by decide) (by decide)), h3])
    exact ⟨o, ((ExecWithin.step func_am (N := 8) (by decide) (by decide) st2
      (ExecWithin.step func_am (N := 8) (by decide) (by decide) st3
      (ExecWithin.step func_am (N := 8) (by decide) (by decide) st45
      (ExecWithin.step func_am (N := 8) (by decide) (by decide) st4 ex5))))).mono (by omega), post⟩

end ProvableZdr.Mallocng.AM
