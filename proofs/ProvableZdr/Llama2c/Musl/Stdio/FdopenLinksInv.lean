import ProvableZdr.Llama2c.Musl.Stdio.FdopenLayout

namespace ProvableZdr.Llama2c.Musl.Stdio.Fdopen
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- Recover the malloc post on the same history, heap
and result as the public FILE return. -/
theorem EndAt.malloc {a o H tid rs} (end_ : EndAt a o H)
    (events : Mallocng.HeapTrace (OpenEntry.callMem a.caller true).current (FileHeap.rule tid) rs) :
    ∃ v m, Allocation a v m H ∧ word m.values 0=word o.values 0 ∧ (allocator tid).post (a.heap v) m rs := by
  obtain ⟨v,m,A,result,ans⟩ := end_
  refine ⟨v,m,A,result,events,H,A.heap,A.kept,?_⟩
  rcases ans with fail|new
  · exact .inl ⟨result.trans fail.1,fail.2.1⟩
  · have size : (word (a.heap v).call.args 7).toNat=allocationBytes := by
      change (word v 7).toNat=_; rw [A.live.di]; rfl
    rw [size,result]
    obtain ⟨rd,wr⟩ := FileHeap.allocationAccess A.heap.inv new.owned
    exact .inr ⟨new.file.rep.nonnull,new.allocs,rd,wr⟩

theorem EndAt.failureField {a o H p n off bits} (end_ : EndAt a o H) (null : word o.values 0=0)
    (kept : (p,n)∈a.keep ∨ (p,n)∈a.H.allocs) (fit : off+bits/8≤n)
    (low : (p+BitVec.ofNat 64 off).toNat+bits/8≤Memory.userLimit)
    (apart : ∀ w∈prefixRanges a.caller, Apart a.caller.mem (p+BitVec.ofNat 64 off) (bits/8) w.1 w.2) :
    field o.store p off bits=field a.caller.mem p off bits := by
  obtain ⟨v,m,A,_,fail|new⟩ := end_
  · rw [fail.2.2]
    apply Eq.trans _ ((prefixFrame a.caller).load low apart)
    rcases kept with k|k
    · exact FileHeap.fieldKept A.heap.keep k fit
    · exact FileHeap.fieldKept A.kept k fit
  · exact (new.file.rep.nonnull null).elim

theorem EndAt.old {a o H} (end_ : EndAt a o H) {p n} (live : (p,n)∈a.H.allocs) : (p,n)∈H.allocs := by
  obtain ⟨_,_,_,_,fail|new⟩ := end_
  · rw [fail.2.1]; exact live
  · rw [new.allocs]; exact List.mem_cons_of_mem _ live

theorem EndAt.opened {a o H} (end_ : EndAt a o H) (nonnull : word o.values 0≠0) :
    Opened o.store (word o.values 0) a.old a.kind ∧ (word o.values 0,allocationBytes)∈H.allocs := by
  obtain ⟨_,_,_,_,fail|new⟩ := end_
  · exact (nonnull fail.1).elim
  · exact ⟨new.file,new.owned⟩

theorem Opened.neOld {k p old kind} (h : Opened k p old kind) : p≠old := by
  intro same
  obtain rfl := same
  exact h.rep.nonnull ((h.back h.rep.nonnull).symm.trans h.prev)

theorem Before.list {a o H fs s phase} (l : Before a fs) (v : View a o H) (g : Persistent l)
    (inv : StdioInv s (FileHeap.owns a.H) fs phase a.caller.mem) :
    Linked o.store 0 (memLoad o.store ListAdd.head 64) (newFiles a o fs) ∧
      ((newFiles a o fs).map (·.ptr)).Nodup ∧ ((newFiles a o fs).map (·.kind)).Nodup ∧ (newFiles a o fs).length≤2 := by
  have headFail (null : word o.values 0=0) : memLoad o.store ListAdd.head 64=memLoad a.caller.mem ListAdd.head 64 := by
    obtain ⟨base,size,off,member,addr,fit⟩ := (g.globals ListAdd.head 64 (by decide)).2
    have h := v.actual.failureField null (.inl member) fit (addr ▸ (by decide : ListAdd.head.toNat+64/8≤Memory.userLimit)) (addr ▸ g.failedHead)
    simpa only [Stdio.field,←addr] using h
  have nextEq (f : OpenFileSlot) (hf : f∈fs) : field o.store f.ptr 112 64=field a.caller.mem f.ptr 112 64 := by
    have old := inv.heapFiles f hf
    have bound := old.2.2.1.readable.1
    have addr := toNat_add_ofNat bound (i:=112) (by decide)
    exact v.fields _ _ 112 64 (.inr old.2.1) (by decide) (by rw [addr]; unfold fileBytes at bound; omega) (g.next f hf)
  have orig := inv.links
  by_cases null : word o.values 0=0
  · simp only [newFiles,null,ite_true]
    refine ⟨?_,inv.distinct,inv.kinds,inv.two⟩
    rw [headFail null]
    cases l with
    | empty => exact orig
    | one f old kind =>
      have hf : f∈[f] := by simp
      have rep := inv.heapFiles f hf
      have low := rep.2.2.1.readable.1
      have addr := toNat_add_ofNat low (i:=104) (by decide)
      have prev := v.actual.failureField (p:=f.ptr) (off:=104) (bits:=64) null (.inr rep.2.1) (by decide)
        (by rw [addr]; unfold fileBytes at low; omega) (g.failedPrev f hf)
      exact ⟨orig.1,prev.trans orig.2.1,(nextEq f hf).trans orig.2.2⟩
  · simp only [newFiles,ite_eq_right null]
    have fresh := (v.actual.opened null).1
    cases l with
    | empty old =>
      exact ⟨⟨fresh.head,fresh.prev,fresh.next.trans old⟩,by simp,by simp,by simp⟩
    | one f old kind =>
      have hf : f∈[f] := by simp
      have nz := (inv.heapFiles f hf).2.2.1.nonnull
      have back := fresh.back (old ▸ nz)
      rw [old] at back
      have ne := fresh.neOld; rw [old] at ne
      exact ⟨⟨fresh.head,fresh.prev,fresh.next.trans old,back,(nextEq f hf).trans orig.2.2⟩,
        by simp [ne],by simp [Ne.symm kind],by simp⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fdopen
