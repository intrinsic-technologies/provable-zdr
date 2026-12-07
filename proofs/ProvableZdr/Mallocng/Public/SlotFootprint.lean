import ProvableZdr.Mallocng.Public.SlotPush
import ProvableZdr.Mallocng.Free.SlowFrame

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call word Range NumDisjoint KeptBytes)
open ProvableZdr.Llama2c.StackWords (slot ranges save_kept)
open AllocSlot (saved spills SavedWords NeedsGroup)

def Below (c : HeapCall) (offset : Nat) (w : Range) : Prop :=
  ∃ k, k≤stackScratch ∧ offset+w.2≤k ∧ w.1=c.call.rsp-BitVec.ofNat 64 k

def SlotWrite (c : HeapCall) (offset : Nat) (w : Range) :=
  Below c offset w ∨ Within w (ctxAddr,ctxSize) ∨ Free.MetaWrite c.H w

theorem Below.sub {c k w} (h : Below c k w) (hp : HeapPre c c.call.args c.call.mem) :
    Within w (scratchBase c,stackScratch) := by
  obtain ⟨i,high,lo,addr⟩ := h
  obtain ⟨a,b⟩ := stack_within (i:=i) (n:=w.2) hp (by omega) high
  exact ⟨addr ▸ a,addr ▸ b⟩

theorem SlotWrite.localWrite {c k w} (h : SlotWrite c k w) (hp : HeapPre c c.call.args c.call.mem) :
    LocalWrite c stackScratch w := h.imp (fun s => s.sub hp) id

/-- All stack writes leading up to slot block zero and its six callee saves.
The class spill ends eight bytes below the lowest public saved word. -/
theorem slot_prefix {c sc d} (input : SlotInput c sc d) :
    ∃ W, KeptBytes (saved c.call) (saved d) W ∧ ∀ w∈W, Below c 48 w := by
  obtain ⟨v,regs,mem,rest⟩ := input.source
  have l : word v 4+12=c.call.rsp-60 := by rw [regs.sp]; bv_omega
  have p : word v 4-8=c.call.rsp-80 := by rw [regs.sp]; bv_omega
  have pushes := (KeptBytes.store (saved c.call) (word v 4+12) ((word v 2).setWidth 32)).trans
    (KeptBytes.store _ (word v 4-8) slotPC)
  have first : KeptBytes (saved c.call) d.mem [(word v 4+12,4),(word v 4-8,8)] := by rw [mem]; exact pushes
  refine ⟨_,first.trans (save_kept d (spills d) d.mem),?_⟩
  intro w hw
  rcases List.mem_append.mp hw with before|after
  · change w∈[(word v 4+12,4),(word v 4-8,8)] at before
    rcases List.mem_cons.mp before with rfl|last
    · exact ⟨60,by decide,by change 48+4≤60; decide,l⟩
    · obtain rfl := List.mem_singleton.mp last
      exact ⟨80,by decide,by change 48+8≤80; decide,p⟩
  · obtain ⟨⟨j,x⟩,hj,rfl⟩ := List.mem_map.mp after
    have bound := j.isLt
    refine ⟨80+8*j.val,by unfold stackScratch; omega,by dsimp; omega,?_⟩
    change slot d j=_
    rw [slot,input.rsp,BitVec.sub_sub,BitVec.ofNat_add]; rfl

theorem meta_subwrite {E H a w} (wf : HeapWF E H) (ha : a∈H.metaAddrs++H.freeAddrs)
    (inside : Within w (a,metaBytes)) : Free.MetaWrite H w := by
  obtain ⟨⟨r,member,rw,sub⟩,apart⟩ := Free.struct_metaWrite wf ha
  exact ⟨⟨r,member,rw,inside.trans sub⟩,fun x hx =>
    NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ inside (apart x hx)⟩

/-- Unlinking a full head writes active[sc] and the links of ring members. -/
theorem dequeue_footprint_wf {E H g} (wf : HeapWF E H)
    (hg : g∈H.metas) (ring : g.addr∈H.rings g.sc) {w} (hw : w∈AllocSlot.dequeueWrites g) :
    Within w (ctxAddr,ctxSize) ∨ Free.MetaWrite H w := by
  have member (a) (h : a∈H.rings g.sc) : a∈H.metaAddrs++H.freeAddrs := by
    obtain ⟨_,x,hx,eq,_⟩ := wf.ringClass g.sc a h
    exact eq ▸ List.mem_append_left _ (List.mem_map_of_mem hx)
  have links := (wf.neighbours hg).1 ring
  rcases List.mem_append.mp hw with old|head
  · split at old
    · cases old
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at old
      rcases old with rfl|rfl
      · exact .inr (meta_subwrite wf (member _ links.1)
          (struct_sub (wf.layout.struct_low (member _ links.1)) (o:=8) (n:=8) (by decide)))
      · exact .inr (meta_subwrite wf (member _ links.2) ⟨Nat.le_refl _,by simp [metaBytes]⟩)
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at head
    rcases head with rfl|rfl
    · exact .inl (activeAddr_within (wf.ringClass _ _ ring).1)
    · exact .inr (meta_subwrite wf (member _ ring) ⟨Nat.le_refl _,by simp [metaBytes]⟩)

theorem dequeue_footprint {c g} (hp : HeapPre c c.call.args c.call.mem)
    (hg : g∈c.H.metas) (ring : g.addr∈c.H.rings g.sc) {w} (hw : w∈AllocSlot.dequeueWrites g) :
    Within w (ctxAddr,ctxSize) ∨ Free.MetaWrite c.H w :=
  dequeue_footprint_wf hp.inv.1 hg ring hw

set_option maxRecDepth 8192 in
/-- The prefix exposes its writes precisely enough to transport the auxiliary
vector on the first call. A heap with initDone zero cannot take the unlink. -/
theorem fresh_prefix {c sc d old} (hp : HeapPre c c.call.args c.call.mem) (input : SlotInput c sc d)
    (needs : NeedsGroup c.H sc old) :
    ∃ W, KeptBytes (saved c.call) (freshMem d old) W ∧
      (∀ w∈W, SlotWrite c 48 w) ∧
      ((freshHeap c.H old).ctx.initDone=0 → ∀ w∈W, Below c 48 w) := by
  obtain ⟨W,kb,slice⟩ := slot_prefix input
  cases needs with
  | empty => exact ⟨_,kb,fun w hw => .inl (slice w hw),fun _ => slice⟩
  | exhausted g hg eq ring _ _ =>
    subst sc
    refine ⟨W ++ AllocSlot.dequeueWrites g,kb.trans (AllocSlot.dequeue_kept (saved d) g),?_,?_⟩
    · intro w hw
      rcases List.mem_append.mp hw with hw|hw
      · exact .inl (slice w hw)
      · exact .inr (dequeue_footprint hp hg (ring ▸ List.mem_cons_self) hw)
    · intro zero
      change c.H.ctx.initDone=0 at zero
      have empty := (hp.inv.1.empty zero).2.1
      rw [empty] at hg; cases hg

end ProvableZdr.Mallocng.Malloc.Public
