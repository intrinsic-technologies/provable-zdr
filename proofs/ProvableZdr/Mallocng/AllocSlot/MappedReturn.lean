import ProvableZdr.Mallocng.AllocSlot.MappedGroupRun
import ProvableZdr.Mallocng.AllocSlot.PublishFrame
import ProvableZdr.Mallocng.Malloc.ClassShape

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (AllInjective NumDisjoint Regs ExecWithin Call savedControls word)

/-- An individually mapped singleton takes the map's actual stride. For all
other new groups the rounded request must cover the nominal class slots. -/
theorem mappedGroup_fits {g : Meta} {sc pages count : Nat} (cls : g.sc=sc) (last : g.lastIdx+1=count)
    (page : g.maplen=pages) (pos : 0<pages)
    (sizing : count=1 ∨ 16+16*sizeClass sc*count≤pages*4096) :
    16+g.stride*(g.lastIdx+1)≤pages*4096 := by
  rw [Meta.stride]
  split
  · next h => rw [h.1,page]; simp; omega
  · next h =>
      have nonzero : g.maplen≠0 := by omega
      rcases sizing with single|fits
      · exact False.elim (h ⟨by omega,nonzero⟩)
      · simpa only [cls,last] using fits

/-- The successful mapped-group continuation returns index zero to the caller
after initializing and queuing the fresh group. The returned heap contains
the self-linked active meta and no pre-existing occupant of index zero. -/
theorem mapped_group_return {E H m} (c : Call) (v : Regs) (addr base : BitVec 64)
    (sc count pages usage : Nat) (old : HeapWF E H) (inj : AllInjective m) (code : E.code=image.code)
    (cls : sc<48) (pos : 0<count) (countBound : count≤32) (pagePos : 0<pages) (pageBound : pages<2^52)
    (aligned : base.toNat % 4096=0) (large : 2048<16*(sizeClass sc*groupCount sc usage)+16)
    (sizing : count=1 ∨ 16+16*sizeClass sc*count≤pages*4096)
    (issued : H.Issued addr) (fresh : addr∉H.metaAddrs++H.freeAddrs) (empty : H.rings sc=[])
    (regs : MappedRegs v addr base sc count (16*sizeClass sc) pages)
    (zero : memLoad m addr 128=0) (spill : memLoad m (word v 4) 128=pairOf addr)
    (rd : Readable m (word v 4) 16) (al : (word v 4).toNat % 16=0)
    (stackCtx : NumDisjoint (word v 4,16) (ctxAddr,ctxSize))
    (saved : SavedWords c m) (sp : word v 4=c.rsp-88) (ret : c.Returnable)
    (control : savedControls v=savedControls c.args) :
    let r : Region := ⟨base,pages*4096,.mmap,.group addr⟩
    let H' := {H with regions:=H.regions++[r]}
    let g := mappedGroup m addr base sc count (16*sizeClass sc) pages
    let out := publishedHeap H' g
    let t := selfLinked {g with avail:=g.avail-1}
    (∃ request planned, Malloc.ChosenClass request sc ∧ request < 131052 ∧
      (planned = groupCount sc usage ∨ planned = 2 ∨ planned = 3 ∨ planned = 5) ∧
      Malloc.MappedSizing g sc planned request) →
    HeapInv E m H' → SlotStack c H' → (∀ r∈H'.regions,NumDisjoint (word v 4,16) r.range) →
    (∀ i,i≤g.lastIdx+1 → Field.Holds m ⟨g.slotStart i-4,1,0⟩) →
    ∃ o, ExecWithin image 124 (blk 67 Fn.alloc_slot.b67 v m []) o ∧ c.Returns o ∧
      o.store=publishedMem (mappedSetup m addr pages) g ∧ word o.values 0=0 ∧ o.values[22]=v[22] ∧
      HeapInv E o.store out ∧ t∈out.metas ∧ out.active sc=addr ∧ ∀ u∈out.slots,u.owner=addr → u.idx≠0 := by
  intro r H' g out t policy inv stack stackRegions bounds
  let stride := 16*sizeClass sc
  have idx : count-1<32 := by omega
  obtain ⟨cc,ll,_,_,pg⟩ := newGroup_fields (pages:=pages) addr base
    (memLoad (mappedSetup m addr pages) (base+8) 8) (by omega : sc<64) idx (Nat.min_le_left _ (4080/stride-1)) pageBound
  change g.sc=sc at cc
  change g.lastIdx=count-1 at ll
  change g.maplen=pages at pg
  obtain ⟨request, planned, chosen, small, counts, policy⟩ := policy
  have shape := (Malloc.freshMapped_bounds chosen small cc counts policy).1
  have fits := mappedGroup_fits cc (by omega : g.lastIdx+1=count) pg pagePos sizing
  have within : Within g.extent r.range := ⟨Nat.le_refl _,Nat.add_le_add_left fits base.toNat⟩
  have origin : GroupOrigin H' g := .mapped (by omega) aligned ⟨.mmap,by rw [pg]; exact List.mem_append_right _ List.mem_cons_self⟩ (pg ▸ fits)
  have sep := GroupApart.newMapping old inv.1 within
  have slot : AreaSlot H' addr := by obtain ⟨a,ha,k,hk,eq,_⟩ := issued; exact ⟨a,ha,k,hk,eq⟩
  have nonzero := (show ∀ c,c<48 → 0<sizeClass c by decide) sc cls
  have cap := GetMeta.sizeClass_le sc
  obtain ⟨w,run,wzero,rsp,df,ctl,heap,member,head,vacant⟩ := mapped_group_publish v [] addr base sc count stride pages usage
    inv inj code cls pos countBound (by dsimp [stride]; omega) (by dsimp [stride]; omega) pageBound large issued fresh empty regs
    zero spill rd al stackCtx stackRegions shape origin sep bounds
  have saved' := mappedPublish_saved inv inj slot (origin.backing inv.1) code (cc ▸ cls) pages stack saved
  obtain ⟨o,done,returns,mem,value,flags⟩ := slot_return c w _ saved' (rsp.trans sp) ret (ctl.trans control)
  exact ⟨o,run.exec done,returns,mem,value.trans wzero,flags.trans df,mem ▸ heap,member,head,vacant⟩

end ProvableZdr.Mallocng.AllocSlot
