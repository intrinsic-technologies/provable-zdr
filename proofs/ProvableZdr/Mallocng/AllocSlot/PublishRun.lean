import ProvableZdr.Mallocng.AllocSlot.PublishedWF
import ProvableZdr.Mallocng.AllocMeta.Frame

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (AllInjective NumDisjoint KeptBytes Range Regs word StepsLe savedControls)

def publishWrites (g : Meta) : List Range := initWrites g++[(g.addr,16),(activeAddr g.sc,8)]

theorem published_kept (m : KernelData) (g : Meta) : KeptBytes m (publishedMem m g) (publishWrites g) :=
  (groupInit_kept m g).trans ((KeptBytes.store _ g.addr (pairOf g.addr)).trans (KeptBytes.store _ _ _))

structure InitRegs (v : Regs) (g : Meta) : Prop where
  ctx : word v 15=ctxAddr
  class12 : word v 12=BitVec.ofNat 64 g.sc
  class14 : word v 14=BitVec.ofNat 64 g.sc
  ptr : word v 5=g.addr
  base : word v 6=g.group
  count2 : word v 2=BitVec.ofNat 64 (g.lastIdx+1)
  count3 : word v 3=BitVec.ofNat 64 (g.lastIdx+1)
  active : word v 7=BitVec.ofNat 64 g.activeIdx
  last : word v 8=BitVec.ofNat 64 g.lastIdx

/-- Starting at the common initializer, the release instructions add a group
to an empty class, preserve the heap invariant and select its first vacant
slot. The returned meta includes the decremented available mask and self-links. -/
theorem newGroup_publish {E H m g} (v : Regs) (s : List (Frame KernelData)) (inv : HeapInv E m H)
    (inj : AllInjective m) (code : E.code=image.code) (cls : g.sc<48) (freeable : g.freeable=true) (masks : g.MasksOk)
    (classBounds : g.ClassedBounds)
    (origin : GroupOrigin H g) (sep : GroupApart H g) (issued : H.Issued g.addr) (fresh : g.addr∉H.metaAddrs++H.freeAddrs)
    (empty : H.rings g.sc=[]) (regs : InitRegs v g) (vals : InitValues m g)
    (nullPrev : g.prev=0) (nullNext : g.next=0) (prev : memLoad m g.addr 64=0)
    (upper : memLoad m (g.addr+34) 48=g.word.extractLsb' 16 48)
    (bounds : ∀ i,i≤g.lastIdx+1 → Field.Holds m ⟨g.slotStart i-4,1,0⟩)
    (spill : memLoad m (word v 4) 128=pairOf g.addr) (rd : Readable m (word v 4) 16)
    (al : (word v 4).toNat % 16=0)
    (stackCtx : NumDisjoint (word v 4,16) (ctxAddr,ctxSize))
    (stackRegions : ∀ r∈H.regions,NumDisjoint (word v 4,16) r.range) :
    let t := selfLinked {g with avail:=g.avail-1}
    ∃ w, StepsLe image 80 (blk 69 Fn.alloc_slot.b69 v m s) (blk 33 Fn.alloc_slot.b33 w (publishedMem m g) s) ∧
      word w 0=0 ∧ word w 4=word v 4 ∧ w[22]=v[22] ∧ savedControls w=savedControls v ∧
      HeapInv E (publishedMem m g) (publishedHeap H g) ∧ t∈(publishedHeap H g).metas ∧
      (publishedHeap H g).active g.sc=t.addr ∧ ∀ u∈(publishedHeap H g).slots,u.owner=t.addr → u.idx≠0 := by
  let t := {g with avail:=g.avail-1}
  have slot : AreaSlot H g.addr := by obtain ⟨A,ha,k,hk,e,_⟩ := issued; exact ⟨A,ha,k,hk,e⟩
  have back := origin.backing inv.1
  have a := back.initArea inv.1.layout inv.2.1 slot code
  have freshMeta : t.addr∉H.metaAddrs := fun h => fresh (List.mem_append_left _ h)
  have uin := (initContext_apart inv.1.layout g.sc cls (Or.inl rfl)).1
  have metaUse : NumDisjoint (g.addr,40) (usageAddr g.sc,8) :=
    NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ uin (inv.1.layout.slot_ctx slot)
  have head : Within (g.group,9) g.extent := ⟨Nat.le_refl _,by dsimp only [Meta.extent]; omega⟩
  have groupUse := NumDisjoint.within head uin (back.apartCtx inv.1.layout)
  have stack (w : Range) (hw : w∈initWrites g) : w.1.toNat+w.2≤Memory.userLimit ∧ NumDisjoint (word v 4,16) w := by
    rcases initWrites_sites a hw with rfl|metaSite|groupSite
    · exact ⟨Nat.le_trans uin.2 inv.2.1.ctxRW.1.1,NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ uin stackCtx⟩
    · obtain ⟨r,hr,_,part,_⟩ := inv.1.layout.slot_region slot
      exact ⟨Nat.le_trans metaSite.2 a.metaR.1,NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ (metaSite.trans part) (stackRegions _ hr)⟩
    · obtain ⟨r,hr,_,part⟩ := back
      exact ⟨Nat.le_trans groupSite.2 a.groupR.1,NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ (groupSite.trans (head.trans part)) (stackRegions _ hr)⟩
  have prep := groupInit_insert inv.1 inv.2.1 inj back code cls issued fresh sep.header (prev.trans nullPrev.symm)
    (vals.next.trans nullNext.symm) upper bounds
  obtain ⟨w,run,zero,sp,df,controls,mem⟩ := groupInit_publish v s inv.2.1 inj a vals ⟨metaUse,groupUse⟩ code cls
    (Nat.mod_lt _ (by decide)) masks.activeLe regs.ctx regs.class12 regs.class14 regs.ptr regs.base regs.count2
    regs.count3 regs.active regs.last empty nullPrev spill rd al stack prep
  have wf := published_wf inv.1 cls freeable masks classBounds vals.avail origin sep issued fresh empty
  have data := (inv.2.2.of_kept (published_kept m g)).congr (H':=publishedHeap H g) rfl rfl rfl rfl
  have eq : publishedHeap H g=singletonHeap H t := queue_consGroup freshMeta empty
  refine ⟨w,run,zero,sp,df,controls,⟨wf,mem,data⟩,eq ▸ List.mem_cons_self,?_,?_⟩
  · rw [eq]
    change (if g.sc=g.sc then [g.addr] else H.rings g.sc).headD 0=g.addr
    simp
  · intro u hu owner _
    change u∈H.slots at hu
    obtain ⟨p,hp,id,_⟩ := inv.1.slotOk u hu
    exact freshMeta (List.mem_map.mpr ⟨p,hp,id.trans owner⟩)

end ProvableZdr.Mallocng.AllocSlot
