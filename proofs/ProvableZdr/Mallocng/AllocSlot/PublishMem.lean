import ProvableZdr.Mallocng.AllocSlot.GroupBacking
import ProvableZdr.Mallocng.AllocSlot.InitValues

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (AllInjective NumDisjoint KeptBytes Regs word StepsLe savedControls)

/-- Take index zero, then queue the resulting unlinked group in its empty class. -/
def publishedHeap (H : HeapState) (g : Meta) : HeapState :=
  let t := {g with avail:=g.avail-1}
  queueState (consGroup H t) t

noncomputable def publishedMem (m : KernelData) (g : Meta) : KernelData :=
  memStore (memStore (groupInitOutput m g) g.addr (pairOf g.addr)) (activeAddr g.sc) g.addr

/-- The incoming meta is fresh, and either backing path has prepared its
page count, null links and zero boundary bytes. The actual eight stores
suffice to insert the new meta into the heap and supply queue's layout. -/
theorem groupInit_insert {E H m g} (wf : HeapWF E H) (mem : HeapMem E m H) (inj : AllInjective m)
    (back : HasBacking H g) (code : E.code=image.code) (cls : g.sc<48)
    (issued : H.Issued g.addr) (fresh : g.addr∉H.metaAddrs++H.freeAddrs)
    (groupApart : ∀ f∈H.fields,NumDisjoint f.range (g.group,9))
    (prev : memLoad m g.addr 64=g.prev) (next : memLoad m (g.addr+8) 64=g.next)
    (upper : memLoad m (g.addr+34) 48=g.word.extractLsb' 16 48)
    (boundaries : ∀ i, i≤g.lastIdx+1 → Field.Holds m ⟨g.slotStart i-4,1,0⟩) :
    let t := {g with avail:=g.avail-1}
    HeapLayout E (consGroup H t) ∧ HeapMem E (groupInitOutput m g) (consGroup H t) := by
  have slot : AreaSlot H g.addr := by
    obtain ⟨A,ha,k,hk,e,_⟩ := issued
    exact ⟨A,ha,k,hk,e⟩
  let t := {g with avail:=g.avail-1}
  have a := back.initArea wf.layout mem slot code
  have inCtx := (initContext_apart wf.layout g.sc cls (Or.inl rfl)).1
  have wu : Writable image.code m (usageAddr g.sc) 8 := code ▸ mem.ctxRW.2.sub inCtx.1 inCtx.2
  have ms : NumDisjoint (g.addr,40) (usageAddr g.sc,8) :=
    NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ inCtx (wf.layout.slot_ctx slot)
  have gs : NumDisjoint g.extent (usageAddr g.sc,8) :=
    NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ inCtx (back.apartCtx wf.layout)
  have small : Within (g.group,9) g.extent := ⟨Nat.le_refl _,by dsimp [Meta.extent]; omega⟩
  have rr := groupInit_reads a inj wu ms (NumDisjoint.within small ⟨Nat.le_refl _,Nat.le_refl _⟩ gs)
  have free : H.slotsOf t.addr=[] := emptySlotsOfFresh wf (fun h => fresh (List.mem_append_left _ h))
  have zone := back.groupZone wf.layout
  exact ⟨consGroup_layout wf.layout issued fresh free zone,consGroup_mem
    (groupInit_oldMem wf mem inj a cls issued fresh groupApart) free (groupInit_metaFields a rr prev next upper)
    (groupInit_groupFields a rr inj (back.low wf.layout) wu.1 gs (back.apartMeta wf.layout slot) boundaries)⟩

/-- Blocks 69–77 initialize the fields of an empty-ring allocation, publish
both self-links and the active head, and select slot zero in the updated heap. -/
theorem groupInit_publish {E H m g} (v : Regs) (s : List (Frame KernelData))
    (mem : HeapMem E m H) (inj : AllInjective m) (a : InitArea m g) (vals : InitValues m g)
    (sep : NumDisjoint (g.addr,40) (usageAddr g.sc,8) ∧ NumDisjoint (g.group,9) (usageAddr g.sc,8))
    (code : E.code=image.code) (cls : g.sc<48) (idx : g.lastIdx<32) (le : g.activeIdx≤g.lastIdx)
    (ctx : word v 15=ctxAddr) (c12 : word v 12=BitVec.ofNat 64 g.sc) (c14 : word v 14=BitVec.ofNat 64 g.sc)
    (ptr : word v 5=g.addr) (base : word v 6=g.group)
    (cnt : word v 2=BitVec.ofNat 64 (g.lastIdx+1)) (c3 : word v 3=BitVec.ofNat 64 (g.lastIdx+1))
    (act : word v 7=BitVec.ofNat 64 g.activeIdx) (endIdx : word v 8=BitVec.ofNat 64 g.lastIdx)
    (empty : H.rings g.sc=[]) (prev : g.prev=0)
    (spill : memLoad m (word v 4) 128=pairOf g.addr) (read : Readable m (word v 4) 16)
    (aligned : (word v 4).toNat % 16=0)
    (stack : ∀ w∈initWrites g,w.1.toNat+w.2≤Memory.userLimit ∧ NumDisjoint (word v 4,16) w)
    (prepared : let t := {g with avail:=g.avail-1}
      HeapLayout E (consGroup H t) ∧ HeapMem E (groupInitOutput m g) (consGroup H t)) :
    ∃ w, StepsLe image 80 (blk 69 Fn.alloc_slot.b69 v m s) (blk 33 Fn.alloc_slot.b33 w (publishedMem m g) s) ∧
      word w 0=0 ∧ word w 4=word v 4 ∧ w[22]=v[22] ∧ savedControls w=savedControls v ∧ HeapMem E (publishedMem m g) (publishedHeap H g) := by
  let t := {g with avail:=g.avail-1}
  obtain ⟨u,initRun,regs⟩ := newGroup_init v m s g mem inj a vals sep code cls idx le ctx c12 c14 ptr base cnt c3 act endIdx
  have k := groupInit_kept m g
  have sp := regs.word 4
  have saved : memLoad (groupInitOutput m g) (word u 4) 128=pairOf g.addr := by
    rw [sp]; exact (k.load_disj inj read.1 stack).trans spill
  obtain ⟨w,suffix,zero,keep,heap⟩ := newGroup_queue (H:=consGroup H t) (g:=t) u s prepared.1 prepared.2
    (inj.of_space k.space) List.mem_cons_self cls empty prev ((regs.word 5).trans ptr) ((regs.word 15).trans ctx)
    ((regs.word 14).trans c14) (sp ▸ k.readable read) (sp ▸ aligned) saved code
  refine ⟨w,initRun.trans suffix,zero,(keep.word 4).trans sp,
    (keep 22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (regs 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),?_,heap⟩
  unfold savedControls
  rw [keep 53,keep 39,regs 53,regs 39] <;> decide

end ProvableZdr.Mallocng.AllocSlot
