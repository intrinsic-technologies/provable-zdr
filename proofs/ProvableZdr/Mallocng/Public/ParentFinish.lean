import ProvableZdr.Mallocng.Public.ParentMapReply

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word Range NumDisjoint KeptBytes)
open AllocSlot hiding blk

/-- Publishing or recycling the currently issued slot changes no older held metadata. -/
inductive ParentEdit (c : HeapCall) (H : HeapState) (depth : Nat) (addr : BitVec 64) (w : Range) : Prop where
  | stack : Below c (entryOffset depth) w → ParentEdit c H depth addr w
  | ring : RingWrite H w → ParentEdit c H depth addr w
  | current : Within w (addr,metaBytes) → ParentEdit c H depth addr w
  | free {a} : a∈H.freeAddrs → Within w (a,metaBytes) → ParentEdit c H depth addr w

theorem parent_slot_location {H : HeapState} {a} (h : H.Issued a) : AreaSlot H a := by
  obtain ⟨A,ha,i,hi,e,_⟩ := h;exact ⟨A,ha,i,hi,e⟩

theorem ParentEdit.apart {c H depth addr w a home m} (hp : HeapPre c c.call.args c.call.mem)
    (mem : MemoryState c m H) (caller : SlotCaller c m H home) (own : H.Issued addr)
    (hi : H.Issued a) (unused : a∉H.metaAddrs++H.freeAddrs) (diff : a≠addr) (edit : ParentEdit c H depth addr w) :
    NumDisjoint (a,16) w := by
  have wf := mem.inv.1
  have links : Within (a,16) (a,metaBytes) := ⟨Nat.le_refl _,by dsimp [metaBytes];omega⟩
  cases edit with
  | stack below =>
    obtain ⟨r,hr,_,part,_⟩ := wf.layout.slot_region (parent_slot_location hi)
    have sub := below.sub hp
    exact NumDisjoint.within (links.trans part)
      (show Within w (scratchBase c,stackScratch+8) from ⟨sub.1,Nat.le_trans sub.2 (by dsimp only;omega)⟩) (caller.stackRegions r hr)
  | ring site => exact NumDisjoint.within links ⟨Nat.le_refl _,Nat.le_refl _⟩ (site.heldApart wf hi unused)
  | current sub => exact NumDisjoint.within links sub (wf.layout.slots_disjoint (parent_slot_location hi) (parent_slot_location own) diff)
  | free member sub =>
    have old := List.mem_append_right H.metaAddrs member
    exact NumDisjoint.within links sub (wf.layout.slots_disjoint (parent_slot_location hi) (parent_slot_location (wf.issued _ old))
      (fun eq => unused (eq ▸ old)))

structure ParentChange (H J : HeapState) (sc : Nat) (addr : BitVec 64) : Prop where
  old : ∀ a, H.Issued a → a∉H.metaAddrs++H.freeAddrs → a≠addr → J.Issued a ∧ a∉J.metaAddrs++J.freeAddrs
  rings : ∀ i,i<sc → J.rings i=H.rings i
  vacancies : Budget.vacancies J=Budget.vacancies H

theorem ParentChange.recycle (H : HeapState) (sc : Nat) (addr : BitVec 64) : ParentChange H (freeQueue H addr) sc addr := by
  refine ⟨?_,fun _ _ => by rw [freeQueue_eq],by rw [freeQueue_eq];rfl⟩
  intro a hi hu ne
  have id : (freeQueue H addr).metaAddrs=H.metaAddrs := by rw [freeQueue_eq] <;> rfl
  refine ⟨by rw [freeQueue_eq];exact hi,?_⟩
  rw [id,freeAddrs_freeQueue];simp only [List.mem_append,List.mem_singleton] at hu ⊢
  rintro (listed|used|eq)
  · exact hu (.inl listed)
  · exact hu (.inr used)
  · exact ne eq

theorem ParentChange.publish {H g} (fresh : g.addr∉H.metaAddrs) (empty : H.rings g.sc=[]) (large : 1<g.sc) :
    ParentChange H (publishedHeap H g) g.sc g.addr := by
  let t := {g with avail:=g.avail-1}
  change ParentChange H (queueState (consGroup H t) t) g.sc g.addr
  rw [queue_consGroup (g:=t) fresh empty]
  refine ⟨?_,?_,?_⟩
  · intro a issued unused ne
    refine ⟨issued,?_⟩
    change a∉(g.addr::H.metaAddrs)++H.freeAddrs
    simpa only [List.cons_append,List.mem_cons,not_or] using And.intro ne unused
  · intro i hi
    change (if i=t.sc then [t.addr] else H.rings i)=H.rings i
    exact ite_eq_right (Nat.ne_of_lt hi)
  · have classes (i : Nat) : Budget.classSlots (singletonHeap H t).metas i =
        (if g.sc=i then Budget.maskSlots t else 0)+Budget.classSlots H.metas i := rfl
    unfold Budget.vacancies
    rw [classes,classes];simp [show g.sc≠0 by omega,show g.sc≠1 by omega]

/-- Concrete writes inherit the upper-stack frame from their footprint, and keep the links
of each older slot through explicit separation from the one published or recycled here. -/
theorem parent_finish_state {c H I J depth sc addr m z home W} {d : Call}
    (hp : HeapPre c c.call.args c.call.mem) (pos : 0<depth) (cap : entryOffset depth≤stackScratch)
    (mem : MemoryState c m I) (caller : SlotCaller c m I home)
    (upper : ParentStackWords c depth d.mem m) (older : ParentHeld H I d.mem m)
    (diff : ∀ a, H.Issued a → a∉H.metaAddrs++H.freeAddrs → a≠addr) (own : I.Issued addr)
    (edit : KeptBytes m z W) (writes : ∀ w∈W, ParentWrite c I depth w ∧ ParentEdit c I depth addr w)
    (change : ParentChange I J sc addr) (inv : HeapInv c.E z J)
    (regions : J.regions=I.regions) (allocs : J.allocs=I.allocs) (base : J.dataBase=I.dataBase) :
    MemoryState c z J ∧ SlotCaller c z J home ∧ ParentStackWords c depth d.mem z ∧ ParentHeld H J d.mem z := by
  obtain ⟨after,caller'⟩ := inner_store_frame hp mem caller edit (fun w hw => ParentWrite.inner pos (writes w hw).1) inv regions allocs base
  have up : ParentStackWords c depth m z := parent_upper_kept hp mem caller cap edit (fun w hw => (writes w hw).1)
  refine ⟨after,caller',fun hk hn => (up hk hn).trans (upper hk hn),?_⟩
  intro a hi hu
  obtain ⟨ih,uh,same⟩ := older a hi hu
  have ne := diff a hi hu
  obtain ⟨remain,fresh⟩ := change.old a ih uh ne
  obtain ⟨r,hr,_,part,lim⟩ := mem.inv.1.layout.slot_region (parent_slot_location ih)
  have links : Within (a,16) (a,metaBytes) := ⟨Nat.le_refl _,by dsimp [metaBytes];omega⟩
  refine ⟨remain,fresh,(edit.load_disj mem.inj (Nat.le_trans (links.trans part).2 lim) ?_).trans same⟩
  intro w hw
  have s := writes w hw
  refine ⟨?_,s.2.apart hp mem caller own ih uh ne⟩
  rcases s.1 with below|ctx|region
  · exact Nat.le_trans (below.sub hp).2 caller.read.1
  · exact Nat.le_trans ctx.2 (by decide)
  · obtain ⟨t,ht,_,sub⟩ := region.region;exact Nat.le_trans sub.2 (mem.inv.1.regionsLow _ ht)

end ProvableZdr.Mallocng.Malloc.Public
