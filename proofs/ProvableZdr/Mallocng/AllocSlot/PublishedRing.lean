import ProvableZdr.Mallocng.AllocSlot.PublishMem
import ProvableZdr.Mallocng.NtfWF

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (NumDisjoint)

def selfLinked (g : Meta) : Meta := {g with prev:=g.addr,next:=g.addr}

def singletonHeap (H : HeapState) (g : Meta) : HeapState :=
  (consGroup H (selfLinked g)).setRing g.sc [g.addr]

theorem queue_consGroup {H g} (fresh : g.addr∉H.metaAddrs) (empty : H.rings g.sc=[]) :
    queueState (consGroup H g) g=singletonHeap H g := by
  have old : H.metas.map (queueMeta g g.addr g.addr)=H.metas := by
    apply Eq.trans (b:=H.metas.map id) _ (List.map_id _)
    apply List.map_congr_left
    intro x hx
    have ne : x.addr≠g.addr := fun e => fresh (List.mem_map.mpr ⟨x,hx,e⟩)
    simp [queueMeta,ne]
  unfold queueState HeapState.updMetas singletonHeap consGroup HeapState.setRing
  simp [empty,old,queueMeta,selfLinked,List.map_cons]

private theorem fresh_ring {E H g} (wf : HeapWF E H) (fresh : g∉H.metaAddrs) : g∉H.ringed := by
  intro h
  obtain ⟨sc,_,ha⟩ := List.mem_flatMap.mp h
  obtain ⟨_,x,hx,eq,_⟩ := wf.ringClass sc g ha
  exact fresh (List.mem_map.mpr ⟨x,hx,eq⟩)

/-- On every other ring the new meta address cannot occur. Its partial-activation
predicate therefore never changes the filter used in the one-partial-group bound. -/
theorem singleton_partial {E H g} (wf : HeapWF E H) (fresh : g.addr∉H.metaAddrs) (sc : Nat) :
    (((singletonHeap H g).rings sc).filter fun a => (singletonHeap H g).metas.any
      fun x => x.addr==a && decide (x.activeIdx<x.lastIdx)).length≤1 := by
  by_cases hit : sc=g.sc
  · subst sc
    have shape : (singletonHeap H g).rings g.sc=[g.addr] := by simp [singletonHeap,HeapState.setRing]
    rw [shape]; exact Nat.le_trans (List.length_filter_le ..) (Nat.le_refl 1)
  · have shape : (singletonHeap H g).rings sc=H.rings sc := by simp [singletonHeap,HeapState.setRing,hit,consGroup]
    rw [shape]
    refine Nat.le_trans (Nat.le_of_eq (congrArg List.length (List.filter_congr fun a ha => ?_))) (wf.ringPartial sc)
    obtain ⟨_,x,hx,owner,_⟩ := wf.ringClass sc a ha
    have ne : g.addr≠a := fun e => fresh (List.mem_map.mpr ⟨x,hx,owner.trans e.symm⟩)
    simp [singletonHeap,HeapState.setRing,consGroup,selfLinked,ne]

theorem singleton_nodup {E H g} (wf : HeapWF E H) (fresh : g.addr∉H.metaAddrs)
    (cls : g.sc<48) (empty : H.rings g.sc=[]) : (singletonHeap H g).ringed.Nodup := by
  have h := ringed_append_nodup (R:=H.rings) cls wf.ringsNodup (fresh_ring wf fresh)
  simpa only [empty,List.nil_append,HeapState.ringed,singletonHeap,HeapState.setRing,consGroup] using h

theorem singleton_prevRings {H g a} (empty : H.rings g.sc=[]) (old : a∈H.ringed) :
    a∈(singletonHeap H g).ringed := by
  obtain ⟨sc,inRange,member⟩ := List.mem_flatMap.mp old
  have ne : sc≠g.sc := by intro e; subst sc; rw [empty] at member; exact List.not_mem_nil member
  exact List.mem_flatMap.mpr ⟨sc,inRange,by simpa [singletonHeap,HeapState.setRing,consGroup,ne] using member⟩

end ProvableZdr.Mallocng.AllocSlot
