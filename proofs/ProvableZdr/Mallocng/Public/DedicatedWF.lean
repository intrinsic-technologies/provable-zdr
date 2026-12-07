import ProvableZdr.Mallocng.Public.DedicatedOwner

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (NumDisjoint)
open AllocSlot

def dedicatedGroup (c : HeapCall) (addr base : BitVec 64) : Meta :=
  ⟨addr,0,0,base,0,0,groupWord 63 0 (dedicatedPages c),0⟩

structure DedicatedShape (g : Meta) (n p : Nat) : Prop where
  cls : g.sc=63
  last : g.lastIdx=0
  freeable : g.freeable=true
  pages : g.maplen=p
  positive : 0<p
  active : g.activeIdx=0
  masks : g.MasksOk
  extent : g.extent.2=p*4096
  fits : n+4≤g.stride

theorem dedicated_shape {c addr base} (place : GroupPlacement c.call.mem base (dedicatedPages c)) :
    DedicatedShape (dedicatedGroup c addr base) (request c) (dedicatedPages c) := by
  let g := dedicatedGroup c addr base
  have pos := place.positive
  have cap := place.ceiling
  have bounded : dedicatedPages c<2^52 := by unfold AddressSpace.userAddressLimit at cap;omega
  obtain ⟨idx,free,cls,pages⟩ := groupWord_fields 63 0 (dedicatedPages c) (by decide) (by decide) bounded
  change g.lastIdx=0 at idx;change g.sc=63 at cls;change g.maplen=dedicatedPages c at pages
  have stride : g.stride=dedicatedPages c*4096-16 := by rw [Meta.stride,idx,pages,ite_eq_left ⟨rfl,Nat.ne_of_gt pos⟩]
  have act : g.activeIdx=0 := rfl
  refine ⟨cls,idx,beq_iff_eq.mpr free,pages,pos,act,?_,?_,?_⟩
  · refine ⟨by change (0 : BitVec 32) &&& 0=0;decide,?_,?_,?_,?_,?_,?_⟩
    · simp [dedicatedGroup]
    · simp [dedicatedGroup]
    · simp [dedicatedGroup]
    · intro i lo hi;rw [act] at lo;rw [idx] at hi;omega
    · rw [act,idx];decide
    · intro _;exact act.trans idx.symm
  · change 16+g.stride*(g.lastIdx+1)=_;rw [stride,idx];omega
  · rw [stride];unfold dedicatedPages;omega

private theorem headerSub (g : Meta) : Within (g.group,8) g.extent :=
  ⟨Nat.le_refl _,by dsimp only [Meta.extent];omega⟩

private theorem ownHeader {E H g f} (back : HasBacking H g) (hl : HeapLayout E H) (hf : f∈HeapState.groupFieldsOf g) :
    f=⟨g.group,8,g.addr⟩ ∨ NumDisjoint f.range (g.group,8) := by
  have hi := back.low hl
  simp only [HeapState.groupFieldsOf,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map,List.mem_range] at hf
  rcases hf with (rfl|rfl)|⟨i,idx,rfl⟩
  · exact .inl rfl
  · have n : (g.group+8).toNat=g.group.toNat+8 := toNat_add_small (c:=8) (by unfold Memory.userLimit at hi;omega)
    exact .inr (.inr (by dsimp only [Field.range];omega))
  · have st := sentinelNat hi (show i≤g.lastIdx+1 by omega)
    exact .inr (.inr (by dsimp only [Field.range];omega))

/-- A dedicated meta is born full with null links, outside all active rings. -/
theorem dedicated_cons_wf {E H g n pages} (wf : HeapWF E H) (shape : DedicatedShape g n pages)
    (zero : g.avail=0 ∧ g.freed=0 ∧ g.prev=0 ∧ g.next=0) (origin : GroupOrigin H g)
    (apart : GroupApart H g) (issued : H.Issued g.addr) (fresh : g.addr∉H.metaAddrs++H.freeAddrs) :
    HeapWF E (consGroup H g) := by
  let X := consGroup H g
  have freshMeta : g.addr∉H.metaAddrs := fun h => fresh (List.mem_append_left _ h)
  have vacant := emptySlotsOfFresh wf freshMeta
  have back := origin.backing wf
  have slot : AreaSlot H g.addr := by obtain ⟨a,ha,k,hk,e,_⟩ := issued; exact ⟨a,ha,k,hk,e⟩
  have layout := consGroup_layout wf.layout issued fresh vacant (back.groupZone wf.layout)
  have add {x : Meta} (hx : x∈H.metas) : x∈X.metas := List.mem_cons_of_mem _ hx
  have nonempty : H.ctx.initDone≠0 := by intro h;obtain ⟨_,ha,_⟩ := issued;rw [(wf.empty h).1] at ha;exact List.not_mem_nil ha
  have metaField {f} (hf : f∈HeapState.metaFieldsOf g) := metaField_within (wf.layout.slot_low slot) hf
  have metaArea := wf.layout.slot_region slot
  refine { wf with
    empty := fun h => False.elim (nonempty h)
    issued := layout.issued
    metasNodup := layout.metasNodup
    metaOk := ?_
    classBounds := ?_
    reuseSafe := ?_
    groupOk := ?_
    slotOk := ?_
    ringClass := ?_
    ringLinked := ?_
    ringTail := ?_
    ringPartial := ?_
    offRing := ?_
    allocsApart := ?_
    groupZone := layout.groupZone
    headerExcl := ?_ }
  · intro x hx;rcases List.mem_cons.mp hx with rfl|old
    · exact ⟨by rw [shape.last];decide,.inr shape.cls,shape.freeable,shape.masks,
        fun _ => ⟨shape.last,shape.pages ▸ Nat.ne_of_gt shape.positive⟩⟩
    · exact wf.metaOk x old
  · intro x hx cls;rcases List.mem_cons.mp hx with rfl|old
    · rw [shape.cls] at cls;omega
    · exact wf.classBounds x old cls
  · intro x hx;rcases List.mem_cons.mp hx with rfl|old
    · exact fun _ => ⟨zero.1,zero.2.1⟩
    · exact wf.reuseSafe x old
  · intro x hx;rcases List.mem_cons.mp hx with rfl|old
    · refine ⟨origin.aligned wf,?_,fun nested => False.elim ((Nat.ne_of_gt shape.positive) (shape.pages.symm.trans nested))⟩
      intro m;cases origin with
      | mapped _ a reg fit => exact ⟨reg,a,fit⟩
      | nested z _ _ _ _ _ _ _ _ _ => exact False.elim (m z)
    · obtain ⟨a,m,n⟩ := wf.groupOk x old;refine ⟨a,m,fun z => ?_⟩
      obtain ⟨s,hs,occ,ptr,p,hp,e,cl,sz⟩ := n z;exact ⟨s,hs,occ,ptr,p,add hp,e,cl,sz⟩
  · intro s hs;obtain ⟨p,hp,owner,geom⟩ := wf.slotOk s hs;exact ⟨p,add hp,owner,geom⟩
  · intro sc a ha;obtain ⟨cls,p,hp,addr,psc⟩ := wf.ringClass sc a ha;exact ⟨cls,p,add hp,addr,psc⟩
  · intro sc i hi;obtain ⟨p,hp,addr,prev,next⟩ := wf.ringLinked sc i hi;exact ⟨p,add hp,addr,prev,next⟩
  · intro sc a ha x hx addr;rcases List.mem_cons.mp hx with rfl|old
    · obtain ⟨_,p,hp,pa,_⟩ := wf.ringClass sc a (List.mem_of_mem_tail ha)
      exact False.elim (freshMeta (List.mem_map.mpr ⟨p,hp,pa.trans addr.symm⟩))
    · exact wf.ringTail sc a ha x old addr
  · intro sc
    refine Nat.le_trans (Nat.le_of_eq (congrArg List.length (List.filter_congr fun a ha => ?_))) (wf.ringPartial sc)
    simp [consGroup,shape.active,shape.last]
  · intro x hx off;rcases List.mem_cons.mp hx with rfl|old
    · exact zero
    · exact wf.offRing x old off
  · intro a ha f hf;rcases (consGroup_fields vacant).mp hf with old|metaField'|group
    · exact wf.allocsApart a ha f old
    · obtain ⟨r,hr,⟨_,group⟩,al,ar⟩ := wf.allocsGroup a ha
      obtain ⟨t,ht,kind,within,_⟩ := metaArea
      have diff : r≠t := by intro e;rw [e,kind] at group;contradiction
      exact NumDisjoint.within (show Within a r.range from ⟨al,ar⟩) ((metaField metaField').trans within)
        (wf.layout.regions_disjoint hr ht diff)
    · exact NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ (back.withinField wf.layout group) (apart.users a ha)
  · intro x hx f hf
    rcases List.mem_cons.mp hx with eq|old
    · subst x
      rcases (consGroup_fields vacant).mp hf with prev|metaField'|group
      · exact .inr (NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ (show Within (g.group,8) (g.group,9) from
          ⟨Nat.le_refl _,by dsimp only;omega⟩) (apart.header f prev))
      · exact .inr (NumDisjoint.within (metaField metaField') (headerSub g) (back.apartMeta wf.layout slot).symm)
      · exact ownHeader back wf.layout group
    · rcases (consGroup_fields vacant).mp hf with prev|metaField'|group
      · exact wf.headerExcl x old f prev
      · have site : (⟨x.group,8,x.addr⟩ : Field)∈H.groupZoneFields := by
          unfold HeapState.groupZoneFields HeapState.groupFields
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨x,old,List.mem_append_left _ List.mem_cons_self⟩))
        exact .inr (NumDisjoint.within (metaField metaField') ⟨Nat.le_refl _,Nat.le_refl _⟩ (wf.layout.slot_groupZone slot site).symm)
      · exact .inr (NumDisjoint.within (back.withinField wf.layout group) ⟨Nat.le_refl _,Nat.le_refl _⟩ (apart.backs x old).symm)

end ProvableZdr.Mallocng.Malloc.Public
