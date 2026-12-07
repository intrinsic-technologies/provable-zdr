import ProvableZdr.Mallocng.Public.ParentFinish

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Regs word Range NumDisjoint KeptBytes)
open AllocSlot hiding blk

theorem parent_recycle_writes {c : HeapCall} {H addr depth w} (wf : HeapWF c.E H)
    (issued : H.Issued addr) (hw : w∈recycleWrites H addr) :
    ParentWrite c H depth w ∧ ParentEdit c H depth addr w := by
  have within {a : BitVec 64} (ha : H.Issued a) (o n : Nat) (le : o+n≤40) :
      Within (a+BitVec.ofNat 64 o,n) (a,metaBytes) := by
    obtain ⟨r,hr,_,part,low⟩ := wf.layout.slot_region (parent_slot_location ha)
    exact struct_sub (Nat.le_trans part.2 low) le
  constructor
  · rcases recycleWrites_scope wf issued hw with rfl|⟨r,hr,kind,sub⟩
    · exact .inr (.inl (by unfold Within;decide))
    · refine .inr (.inr ⟨⟨r,hr,by rw [kind];rfl,sub⟩,?_⟩)
      intro x hx
      obtain ⟨t,ht,⟨_,group⟩,lo,hi⟩ := wf.allocsGroup x hx
      have ne : t≠r := by rintro rfl;rw [kind] at group;cases group
      exact NumDisjoint.within ⟨lo,hi⟩ sub (wf.layout.regions_disjoint ht hr ne)
  · rcases List.mem_append.mp hw with clear|queue
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at clear
      rcases clear with rfl|rfl|rfl
      · exact .current (within issued 32 8 (by decide))
      · exact .current (by simpa using within issued 0 16 (by decide))
      · exact .current (within issued 16 16 (by decide))
    · cases e : H.frees with
      | nil =>
        simp only [recycleQueueWrites,e,List.mem_cons,List.not_mem_nil,or_false] at queue
        rcases queue with rfl|rfl
        · exact .current (by simpa using within issued 0 16 (by decide))
        · exact .ring (.ctx (by unfold Within;decide))
      | cons f fs =>
        obtain ⟨head,tail⟩ := freeEnds_mem e
        simp only [recycleQueueWrites,e,List.mem_cons,List.not_mem_nil,or_false] at queue
        rcases queue with rfl|rfl|rfl|rfl
        · exact .current (within issued 8 8 (by decide))
        · exact .current (by simpa using within issued 0 8 (by decide))
        · exact .free tail (within (wf.issued _ (List.mem_append_right _ tail)) 8 8 (by decide))
        · exact .free head (by simpa using within (wf.issued _ (List.mem_append_right _ head)) 0 8 (by decide))

theorem parent_publish_writes {c H m g depth w} (inv : HeapInv c.E m H) (issued : H.Issued g.addr)
    (back : HasBacking H g) (apart : GroupApart H g) (code : c.E.code=image.code)
    (cls : g.sc<48) (hw : w∈mappedWrites g) :
    ParentWrite c H depth w ∧ ParentEdit c H depth g.addr w := by
  have area := back.initArea inv.1.layout inv.2.1 (parent_slot_location issued) code
  have metaSite {x} (sub : Within x (g.addr,40)) : ParentWrite c H depth x ∧ ParentEdit c H depth g.addr x :=
    ⟨.inr (.inr (issued_write inv.1 issued sub)),.current sub⟩
  have ctx {x} (sub : Within x (ctxAddr,ctxSize)) : ParentWrite c H depth x ∧ ParentEdit c H depth g.addr x :=
    ⟨.inr (.inl sub),.ring (.ctx sub)⟩
  rcases List.mem_append.mp hw with setup|rest
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at setup
    rcases setup with rfl|rfl
    · exact metaSite (struct_sub area.metaR.1 (o:=32) (n:=8) (by decide))
    · exact ctx (by unfold Within;decide)
  · rcases List.mem_append.mp rest with init|queue
    · rcases initWrites_sites area init with rfl|mw|group
      · exact ctx (initContext_apart inv.1.layout g.sc cls (Or.inl rfl)).1
      · exact metaSite mw
      · obtain ⟨r,hr,⟨a,kind⟩,part⟩ := back
        have header : Within (g.group,9) g.extent := ⟨Nat.le_refl _,by dsimp [Meta.extent];omega⟩
        have sub := group.trans header
        exact ⟨.inr (.inr ⟨⟨r,hr,by rw [kind];rfl,sub.trans part⟩,
          fun x hx => NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ sub (apart.users x hx)⟩),
          .ring (.group hr kind (sub.trans part))⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at queue
      rcases queue with rfl|rfl
      · exact metaSite ⟨Nat.le_refl _,by dsimp;omega⟩
      · exact ctx (activeAddr_within cls)

/-- Both failure continuations recycle their newly issued token and retain the other held slots. -/
theorem parent_recycle_output {c home d H I sc n depth m addr out} (p : ParentInput c home d H sc n depth)
    (mem : MemoryState c m I) (caller : SlotCaller c m I home) (upper : ParentStackWords c depth d.mem m)
    (held : ParentHeld H I d.mem m) (older : ∀ a, H.Issued a → a∉H.metaAddrs++H.freeAddrs → a≠addr)
    (issued : I.Issued addr) (rings : ∀ i,i<sc → I.rings i=H.rings i) (vacancies : Budget.vacancies I=Budget.vacancies H)
    (init : I.ctx.initDone=1) (route : Budget.SlotPath sc n H (freeQueue I addr)) (ret : d.Returns out)
    (df : out.values[22].get 1=0) (ax : word out.values 0=0xffffffff)
    (stores : out.store=recycleQueue (clearUnused m addr) I addr) (inv : HeapInv c.E out.store (freeQueue I addr)) :
    ParentOutput c home d H sc n depth out (freeQueue I addr) := by
  have change := ParentChange.recycle I sc addr
  have cap : entryOffset depth≤stackScratch := by have := p.levels;unfold entryOffset stackScratch;omega
  obtain ⟨fr,caller',up,held'⟩ := parent_finish_state p.publicPre p.positive cap mem caller upper held older issued
    (stores ▸ recycle_kept m I addr) (fun _ hw => parent_recycle_writes mem.inv.1 issued hw)
    change inv (by rw [freeQueue_eq]) (by rw [freeQueue_eq];rfl) (by rw [freeQueue_eq])
  exact ⟨ret,df,fr,caller',up,held',fun i hi => (change.rings i hi).trans (rings i hi),
    change.vacancies.trans vacancies,by rw [freeQueue_eq];exact init,route,.inl (by rw [ax];decide)⟩

end ProvableZdr.Mallocng.Malloc.Public
