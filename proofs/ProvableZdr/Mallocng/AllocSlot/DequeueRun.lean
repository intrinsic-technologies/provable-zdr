import ProvableZdr.Mallocng.AllocSlot.DequeueBlocks
import ProvableZdr.Mallocng.AllocSlot.DequeueWF
import ProvableZdr.Mallocng.AllocSlot.Stack
import ProvableZdr.Mallocng.AllocSlot.Epilogue

/-! An exhausted head leaves the ring with its occupied slots intact. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call NumDisjoint Range StepsLe KeptBytes AllInjective)
open ProvableZdr.Llama2c.StackWords

/-- The class head has already been updated when block 19 clears the detached links. -/
def unlinkedStore (m : KernelData) (g : Meta) : KernelData :=
  if g.next = g.addr then memStore m (activeAddr g.sc) (0 : BitVec 64)
  else memStore (memStore (memStore m (g.prev + 8) g.next) g.next g.prev) (activeAddr g.sc) g.next

def dequeuedStore (m : KernelData) (g : Meta) : KernelData :=
  memStore (unlinkedStore m g) g.addr (0 : BitVec 128)

def dequeueWrites (g : Meta) : List Range :=
  (if g.next = g.addr then [] else [(g.prev + 8, 8), (g.next, 8)]) ++
    [(activeAddr g.sc, 8), (g.addr, 16)]

theorem dequeue_kept (m : KernelData) (g : Meta) : KeptBytes m (dequeuedStore m g) (dequeueWrites g) := by
  unfold dequeuedStore unlinkedStore dequeueWrites
  split
  · exact (KeptBytes.store m _ (0 : BitVec 64)).trans (KeptBytes.store _ _ (0 : BitVec 128))
  · exact (((KeptBytes.store m _ g.next).trans (KeptBytes.store _ _ g.prev)).trans
      (KeptBytes.store _ _ g.next)).trans (KeptBytes.store _ _ (0 : BitVec 128))

theorem DequeueKeeps.word {v w} (h : DequeueKeeps v w) (i : Nat) (hi : i < Reg.count := by decide)
    (a : i ≠ 0 := by decide) (b : i ≠ 6 := by decide) (c : i ≠ 19 := by decide) (d : i ≠ 23 := by decide) :
    word w i hi = word v i hi := congrArg (Value.get 64) (h i hi a b c d)

private theorem unlink_prefix {E H g rest m} (v : Regs) (s : List (Frame KernelData))
    (inv : HeapInv E m H) (inj : AllInjective m) (hg : g ∈ H.metas)
    (head : H.rings g.sc = g.addr :: rest) (codeEq : E.code = code)
    (ctx : word v 15 = ctxAddr) (index : word v 1 = BitVec.ofNat 64 g.sc + 10)
    (ptr : word v 2 = g.addr) (link : word v 6 = g.next) :
    ∃ u, StepsLe image 40 (blk 17 Fn.alloc_slot.b17 v m s)
      (blk 19 Fn.alloc_slot.b19 u (unlinkedStore m g) s) ∧ DequeueKeeps v u ∧
      HeapMem E (dequeuedStore m g) (dequeueState H g) := by
  have layout := inv.1.layout
  have mem := inv.2.1
  have atHead : g.addr ∈ H.rings g.sc := head ▸ List.mem_cons_self
  have cls := (inv.1.ringClass _ _ atHead).1
  have active : H.active g.sc = g.addr := by simp [HeapState.active, head]
  have wA := mem.ctxRW.2.sub (activeAddr_within cls).1 (activeAddr_within cls).2
  rw [codeEq] at wA
  obtain ⟨a, first, n, k⟩ := b17_links v m s g ptr link
  have ctxA := (k.word 15).trans ctx
  have ixA := (k.word 1).trans index
  have ptrA := (k.word 2).trans ptr
  by_cases alone : g.next = g.addr
  · obtain ⟨ring, prev, _, _⟩ := ring_alone inv.1 hg alone
    rw [ite_eq_left alone] at first
    obtain ⟨u, last, kept⟩ := b22_clearHead a m s g.sc cls ctxA ixA wA
    rw [unlinkedStore, ite_eq_left alone]
    refine ⟨u, ?_, k.trans kept, ?_⟩
    · exact ((StepsLe.blockAt (n := 8) func_alloc_slot first (by decide)).trans
        (StepsLe.blockAt (n := 8) func_alloc_slot last (by decide))).mono (by decide)
    · simpa only [dequeuedStore, unlinkedStore, ite_eq_left alone] using mem.dequeueOnly layout inj hg cls ring prev alone
  · rw [ite_eq_right alone] at first
    obtain ⟨_, nextMeta, memNext, nextAddr, _⟩ := inv.1.ringClass _ _ ((inv.1.neighbours hg).1 atHead).2
    have nz := layout.meta_ne_zero (List.mem_append_left _ (List.mem_map_of_mem memNext))
    rw [nextAddr] at nz
    obtain ⟨_, _, prevNe, ⟨pm, hp, pa⟩, ⟨nm, hn, na⟩, activeNext, _⟩ := ring_multi inv.1 hg nz alone
    have prevMem := mem.setNext layout inj hp g.next
    rw [pa] at prevMem
    have oldPrev : g ∈ (H.updMetas (setNextOf g.prev g.next)).metas := by
      have h := mem_updMetas (Φ := setNextOf g.prev g.next) hg
      simpa only [setNextOf, ite_eq_right (Ne.symm prevNe)] using h
    have prevFacts := MetaFacts.of_fields fun f hf => prevMem.fields f (HeapState.mem_fields_meta oldPrev hf)
    have linked := mem.unlinkNeighbours layout inj hp hn pa na (g := g)
    have old : g ∈ (H.updMetas (setPrevOf g.next g.prev ∘ setNextOf g.prev g.next)).metas := by
      have h := mem_updMetas (Φ := setPrevOf g.next g.prev ∘ setNextOf g.prev g.next) hg
      rwa [unlinked_self prevNe alone] at h
    have newFacts := MetaFacts.of_fields fun f hf => linked.fields f (HeapState.mem_fields_meta old hf)
    have loadHead := (active_fact linked cls).2.trans active
    have facts := MetaFacts.of_fields fun f hf => mem.fields f (HeapState.mem_fields_meta hg hf)
    have pmem : g.prev ∈ H.metaAddrs ++ H.freeAddrs := pa ▸ List.mem_append_left _ (List.mem_map_of_mem hp)
    have nmem : g.next ∈ H.metaAddrs ++ H.freeAddrs := na ▸ List.mem_append_left _ (List.mem_map_of_mem hn)
    have span := struct_sub (layout.struct_low pmem) (o := 8) (n := 8) (by decide)
    have wP := (HeapInv.struct_writable layout mem pmem).2.sub span.1 span.2
    have wN : Writable E.code m g.next 8 := (HeapInv.struct_writable layout mem nmem).2.sub
      (Nat.le_refl _) (by unfold metaBytes; omega)
    rw [codeEq] at wP wN
    obtain ⟨b, unlink, kb⟩ := b18_unlink a m s g cls ctxA ixA ptrA n facts wP prevFacts.prev.2 wN
      loadHead (active_fact mem cls).1
    have k2 := k.trans kb
    obtain ⟨u, advance, ku⟩ := b21_advance b _ s g cls
      ((k2.word 15).trans ctx)
      ((k2.word 1).trans index)
      ((k2.word 2).trans ptr)
      newFacts ((wA.memStore _ _).memStore _ _)
    rw [unlinkedStore, ite_eq_right alone]
    refine ⟨u, ?_, k2.trans ku, ?_⟩
    · exact (((StepsLe.blockAt (n := 8) func_alloc_slot first (by decide)).trans
        (StepsLe.blockAt (n := 20) func_alloc_slot unlink (by decide))).trans
        (StepsLe.blockAt (n := 12) func_alloc_slot advance (by decide)))
    · simpa only [dequeuedStore, unlinkedStore, ite_eq_right alone] using
        mem.dequeueHead layout inj hg hp hn pa na prevNe alone cls (activeNext active).1

/-- From the link comparison to the next head's mask test or the empty ring's group
allocation. The removed head stays in the heap, preserving its live slots. -/
theorem dequeue_run {E H g rest m} (v : Regs) (s : List (Frame KernelData))
    (inv : HeapInv E m H) (inj : AllInjective m) (hg : g ∈ H.metas)
    (head : H.rings g.sc = g.addr :: rest) (codeEq : E.code = code)
    (avail : g.avail = 0) (freed : g.freed = 0)
    (ctx : word v 15 = ctxAddr) (index : word v 1 = BitVec.ofNat 64 g.sc + 10)
    (arg : word v 14 = BitVec.ofNat 64 g.sc) (ptr : word v 2 = g.addr) (link : word v 6 = g.next) :
    let z := dequeuedStore m g
    ∃ u, StepsLe image 64 (blk 17 Fn.alloc_slot.b17 v m s)
      (if rest.headD 0 = 0 then blk 131 Fn.alloc_slot.b131 u z s else blk 4 Fn.alloc_slot.b4 u z s) ∧
      (rest.headD 0 ≠ 0 → word u 6 = rest.headD 0) ∧ DequeueKeeps v u ∧
      HeapInv E z (dequeueState H g) ∧ AllInjective z := by
  have cls := (inv.1.ringClass _ _ (head ▸ List.mem_cons_self)).1
  obtain ⟨a, path, kept, mem⟩ := unlink_prefix v s inv inj hg head codeEq ctx index ptr link
  have addr := (kept.word 2).trans ptr
  have ctxA := (kept.word 15).trans ctx
  have argA := (kept.word 14).trans arg
  have wG : Writable image.code m g.addr 16 := by
    have wr := (HeapInv.struct_writable inv.1.layout inv.2.1
      (List.mem_append_left _ (List.mem_map_of_mem hg))).2
    rw [codeEq] at wr
    exact wr.sub (Nat.le_refl _) (by unfold metaBytes; omega)
  have wr : Writable image.code (unlinkedStore m g) g.addr 16 := by
    unfold unlinkedStore; split
    · exact wG.memStore _ _
    · exact ((wG.memStore _ _).memStore _ _).memStore _ _
  have headRead := active_fact mem cls
  have act : (dequeueState H g).active g.sc = rest.headD 0 := by rw [dequeueState_active, head, List.erase_cons_head]
  obtain ⟨b, step, next, kb⟩ := b19_clearLinks a _ s g cls ctxA argA addr wr (rest.headD 0)
    headRead.1 (headRead.2.trans act)
  have frame := dequeue_kept m g
  have data := inv.2.2.of_kept frame
  have post : HeapInv E (dequeuedStore m g) (dequeueState H g) :=
    ⟨dequeue_wf inv.1 hg head avail freed, mem, data.budget, data.noFile, data.regionsAnon, data.foreignMapped, data.brk⟩
  have inj' := AllInjective.of_space frame.space inj
  by_cases empty : rest.headD 0 = 0
  · simp only [ite_eq_left empty] at step ⊢
    obtain ⟨u, jump, ku⟩ := b20_newGroup b _ s
    exact ⟨u, ((path.trans (StepsLe.blockAt (n := 16) func_alloc_slot step (by decide))).trans
      (StepsLe.blockAt (n := 8) func_alloc_slot jump (by decide))), fun h => (h empty).elim,
      (kept.trans kb).trans ku, post, inj'⟩
  · simp only [ite_eq_right empty] at step ⊢
    exact ⟨b, (path.trans (StepsLe.blockAt (n := 16) func_alloc_slot step (by decide))).mono (by decide),
      fun _ => next, kept.trans kb, post, inj'⟩

end ProvableZdr.Mallocng.AllocSlot
