import ProvableZdr.Mallocng.AllocSlot.PublishedHeader
import ProvableZdr.Mallocng.AllocSlot.GroupOrigin

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86Proofs LinuxUser LinuxUserProofs

/-- Publishing an initialized classed group in its empty ring restores the
whole heap invariant. Existing rings keep their activation and link facts.
Freshness and separation apply to both backing sources. -/
theorem singleton_wf {E H g} (wf : HeapWF E H) (cls : g.sc<48) (freeable : g.freeable=true)
    (masks : g.MasksOk) (bounds : g.ClassedBounds) (reuse : g.ReuseSafe) (origin : GroupOrigin H g) (sep : GroupApart H g)
    (issued : H.Issued g.addr) (fresh : g.addr∉H.metaAddrs++H.freeAddrs) (empty : H.rings g.sc=[]) :
    HeapWF E (singletonHeap H g) := by
  let X := singletonHeap H g
  have freshMeta : g.addr∉H.metaAddrs := fun h => fresh (List.mem_append_left _ h)
  have vacant := emptySlotsOfFresh wf freshMeta
  have back := origin.backing wf
  have slot : AreaSlot H g.addr := by obtain ⟨a,ha,k,hk,e,_⟩ := issued; exact ⟨a,ha,k,hk,e⟩
  have defs : ∀ {x}, x∈H.metas → x∈X.metas := fun hx => List.mem_cons_of_mem _ hx
  have head : selfLinked g∈X.metas := List.mem_cons_self
  have eqRing : X.rings g.sc=[g.addr] := by simp [X,singletonHeap,HeapState.setRing]
  have other (sc : Nat) (ne : sc≠g.sc) : X.rings sc=H.rings sc := by simp [X,singletonHeap,consGroup,HeapState.setRing,ne]
  have newLayout := (consGroup_layout (g:=selfLinked g) wf.layout issued fresh vacant (back.groupZone wf.layout)).setRing g.sc [g.addr]
  change HeapLayout E X at newLayout
  have gmem : g.addr∈X.ringed := mem_ringed cls (eqRing ▸ List.mem_singleton_self _)
  have notzero : H.ctx.initDone≠0 := by
    intro zero
    obtain ⟨a,ha,_⟩ := issued
    rw [(wf.empty zero).1] at ha
    exact List.not_mem_nil ha
  change HeapWF E X
  refine ⟨wf.init,fun e => False.elim (notzero e),wf.areaAligned,wf.areaRegion,wf.areasNodup,newLayout.issued,
    newLayout.metasNodup,wf.availCount,wf.availMeta,?_,?_,?_,?_,?_,wf.slotKeys,?_,?_,wf.freeLinked,
    singleton_nodup wf freshMeta cls empty,?_,singleton_partial wf freshMeta,?_,
    wf.reserve,wf.reserveAligned,wf.brkOk,wf.regionsDisjoint,wf.regionsLow,wf.regionsForeign,wf.regionsCode,
    wf.regionsCtx,fun _ ha _ hf => singleton_allocsApart wf slot back sep vacant ha hf,wf.allocsGroup,newLayout.groupZone,
    fun _ hx _ hf => singleton_headerExcl wf slot back sep vacant hx hf,wf.staticApart,wf.regionsPos,
    wf.regionsAboveZero,wf.regionsBelowTaskSize⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|old
    · exact ⟨Nat.mod_lt _ (by decide),Or.inl cls,freeable,⟨masks.disjoint,masks.availIn,masks.freedIn,masks.availActive,masks.inactiveFreed,masks.activeLe,masks.classZeroFull⟩,fun bad => by change g.sc=63 at bad; omega⟩
    · exact wf.metaOk x old
  · intro x hx range
    rcases List.mem_cons.mp hx with rfl | old
    · exact bounds.of_word rfl
    · exact wf.classBounds x old range
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | old
    · exact reuse
    · exact wf.reuseSafe x old
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|old
    · refine ⟨origin.aligned wf,?_,?_⟩
      · intro mapped
        cases origin with
        | mapped _ aligned reg fits => exact ⟨reg,aligned,fits⟩
        | nested n _ _ _ _ _ _ _ _ _ => exact False.elim (mapped n)
      · intro nested
        cases origin with
        | mapped n _ _ _ => exact False.elim (n nested)
        | nested _ s hs occ ptr p hp owns larger fits => exact ⟨s,hs,occ,ptr,p,defs hp,owns,larger,fits⟩
    · obtain ⟨aligned,mapped,nested⟩ := wf.groupOk _ old
      refine ⟨aligned,mapped,fun h => ?_⟩
      obtain ⟨s,hs,occ,ptr,p,hp,owns,larger,fits⟩ := nested h
      exact ⟨s,hs,occ,ptr,p,defs hp,owns,larger,fits⟩
  · intro s hs
    obtain ⟨p,hp,addr,geom⟩ := wf.slotOk _ hs
    exact ⟨p,defs hp,addr,geom⟩
  · intro sc a ha
    by_cases eq : sc=g.sc
    · subst sc
      rw [eqRing] at ha
      obtain rfl := List.mem_singleton.mp ha
      exact ⟨cls,selfLinked g,head,rfl,rfl⟩
    · rw [other _ eq] at ha
      obtain ⟨range,p,hp,addr,pcl⟩ := wf.ringClass _ _ ha
      exact ⟨range,p,defs hp,addr,pcl⟩
  · intro sc i hi
    by_cases eq : sc=g.sc
    · subst sc
      have at0 : i=0 := by rw [eqRing] at hi; simpa using hi
      subst i
      refine ⟨selfLinked g,head,?_⟩
      simp [X,singletonHeap,HeapState.setRing,consGroup,selfLinked]
    · have old : i<(H.rings sc).length := by rwa [←other _ eq]
      obtain ⟨p,hp,addr,prev,next⟩ := wf.ringLinked _ i old
      refine ⟨p,defs hp,?_⟩
      simpa [X,singletonHeap,HeapState.setRing,consGroup,eq] using And.intro addr (And.intro prev next)
  · intro sc a tail x hx addr
    by_cases eq : sc=g.sc
    · subst sc; rw [eqRing] at tail; exact False.elim (List.not_mem_nil tail)
    · rw [other _ eq] at tail
      rcases List.mem_cons.mp hx with rfl|old
      · obtain ⟨_,p,hp,paddr,_⟩ := wf.ringClass sc a (List.mem_of_mem_tail tail)
        exact False.elim (freshMeta (List.mem_map.mpr ⟨p,hp,paddr.trans addr.symm⟩))
      · exact wf.ringTail sc a tail x old addr
  · intro x hx off
    rcases List.mem_cons.mp hx with rfl|old
    · exact False.elim (off gmem)
    · exact wf.offRing x old (fun hr => off (singleton_prevRings empty hr))

theorem published_wf {E H g} (wf : HeapWF E H) (cls : g.sc<48) (freeable : g.freeable=true)
    (masks : g.MasksOk) (bounds : g.ClassedBounds) (initial : g.avail=(2:BitVec 32) <<< g.activeIdx - 1)
    (origin : GroupOrigin H g) (sep : GroupApart H g) (issued : H.Issued g.addr)
    (fresh : g.addr∉H.metaAddrs++H.freeAddrs) (empty : H.rings g.sc=[]) :
    HeapWF E (publishedHeap H g) := by
  let t := {g with avail:=g.avail-1}
  have ot : GroupOrigin H t := by
    cases origin with
    | mapped p a r f => exact .mapped p a r f
    | nested p s hs occ ptr q hq e c f => exact .nested p s hs occ ptr q hq e c f
  have st : GroupApart H t := ⟨sep.header,sep.users,sep.backs⟩
  change HeapWF E (queueState (consGroup H t) t)
  rw [queue_consGroup (g:=t) (fun h => fresh (List.mem_append_left _ h)) empty]
  exact singleton_wf (g:=t) wf cls freeable (newGroup_takeZero masks initial).1 (bounds.of_word rfl) (reuseSafe_afterZero masks initial) ot st issued fresh empty

end ProvableZdr.Mallocng.AllocSlot
