import ProvableZdr.Llama2c.ReadCheckpoint.OpenedFile
import ProvableZdr.Mallocng.Budget.History

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

theorem closeKeepOfOpen {c : Call} {above} : ∀ x∈closeKeep c.rsp above, x∈openKeep c above := by
  intro x hx
  simp only [closeKeep,openKeep,openStaticKeep,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
  rcases hx with (stat|(rfl|rfl))|words
  · exact .inl (.inl (.inl (.inl (.inl stat))))
  · simp
  · simp
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp words
    apply Or.inl; apply Or.inr; apply List.mem_map.mpr
    exact ⟨i,List.mem_range.mpr (Nat.lt_trans (List.mem_range.mp hi) (by decide : 4<5)),rfl⟩

private theorem regionGap {E H} {x : Range} (wf : HeapWF E H) (foreign : FileHeap.Foreign E x.1 x.2) :
    ∀ r∈H.regions, NumDisjoint r.range x := by
  obtain ⟨y,hy,lo,hi⟩ := foreign
  exact fun r hr => NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ ⟨lo,hi⟩ (wf.regionsForeign r hr _ hy)

private theorem heapWindowOff {E H tp rsp above m} (wf : HeapWF E H)
    (l : StdioLayout E tp rsp 2208 above) (w : Window m rsp 2208 above) :
    OffHeapRange H (windowRange rsp 2208 above) := by
  have b := l.stackBase
  have end_ : ∀ f∈rodataFields++globalFields, f.addr.toNat+f.width≤0x419000 := by decide +kernel
  refine ⟨w.read.1,regionGap wf l.stackForeign,?_,?_⟩
  · left; change ctxAddr.toNat+ctxSize≤(rsp-BitVec.ofNat 64 2208).toNat
    rw [w.base]; exact Nat.le_trans (by decide) b
  · intro f hf; left
    change f.addr.toNat+f.width≤(rsp-BitVec.ofNat 64 2208).toNat; rw [w.base]; exact Nat.le_trans (end_ f hf) b

/-- Rebuild the larger close-call window at malloc's return. The image,
TLS and stack are foreign to the new regions, and the retained ranges
were explicitly supplied to the allocator by fopen. -/
theorem heapAtFileMalloc {a : Fopen.Context} {above H' inner args} {m o : Fdopen.Out}
    (l : StdioLayout a.E a.tp a.caller.rsp 2208 above)
    (old : HeapHere a.E a.H a.tp a.keep a.caller.mem a.caller.rsp 1120 above)
    (w : Window m.store a.caller.rsp 2208 above)
    (A : Fdopen.Allocation (a.wrap inner) args m H')
    (finished : Fdopen.Finished (a.wrap inner) m H' o)
    (sub : ∀ x∈closeKeep a.caller.rsp above, x∈a.keep) :
    HeapHere a.E H' a.tp (closeKeep a.caller.rsp above) m.store a.caller.rsp 2208 above := by
  let wf := A.heap.inv.1
  have foreignTP : FileHeap.Foreign a.E a.tp 8 := ⟨_,l.dataSeg,by rw [l.tpEq]; decide,by rw [l.tpEq]; decide⟩
  have foreignErr : FileHeap.Foreign a.E (errnoAddr a.tp) 4 := ⟨_,l.dataSeg,by rw [l.tpEq]; decide,by rw [l.tpEq]; decide⟩
  have tp := old.tpOff
  have err := old.errnoOff
  have init := initOfAlloc A.heap.inv finished.owned
  refine ⟨w,A.heap.inv,A.heap.sys,A.heap.errno,?_,heapWindowOff wf l w,
    ⟨tp.low,regionGap wf foreignTP,tp.ctx,tp.statics⟩,⟨err.low,regionGap wf foreignErr,err.ctx,err.statics⟩,
    fun z => (init z).elim,fun x hx => ⟨(A.heap.keepAfterAtLeastOne x (sub x hx)).1,(old.keepOff x (sub x hx)).2⟩,
    fun x hx => (A.heap.keepAfterAtLeastOne x (sub x hx)).2⟩
  rw [l.tpEq]; exact ⟨by decide,.inl (Nat.le_trans (by decide : (0x418078 : Ptr).toNat+8≤0x419000) l.stackBase)⟩

theorem heapAfterFileInit {a : Fopen.Context} {above H' m o inner args}
    (l : StdioLayout a.E a.tp a.caller.rsp 2208 above)
    (top : 8≤above) (empty : a.old=0) (sp : inner.rsp=a.caller.rsp-48)
    (A : Fdopen.Allocation (a.wrap inner) args m H')
    (finished : Fdopen.Finished (a.wrap inner) m H' o)
    (h : HeapHere a.E H' a.tp (closeKeep a.caller.rsp above) m.store a.caller.rsp 2208 above) :
    HeapHere a.E H' a.tp (closeKeep a.caller.rsp above) o.store a.caller.rsp 2208 above := by
  let ptr := word o.values 0
  have owner : (ptr,allocationBytes)∈H'.allocs := finished.owned
  have entire := (FileHeap.allocationAccess h.inv owner).1.1
  have tpGap : NumDisjoint (a.tp,8) (ptr,allocationBytes) := (alloc_foreign h.inv owner
    (show FileHeap.Foreign a.E a.tp 8 from ⟨_,l.dataSeg,by rw [l.tpEq]; decide,by rw [l.tpEq]; decide⟩)).symm
  have safeField (off n : Nat) (lo : off<1264) (hi : off+n≤1264) :
      HeapSafe H' a.tp (ptr+BitVec.ofNat 64 off,n) := by
    have addr := toNat_add_ofNat entire (i:=off) lo
    have sub : Within (ptr+BitVec.ofNat 64 off,n) (ptr,allocationBytes) := by
      change ptr.toNat≤(ptr+BitVec.ofNat 64 off).toNat ∧ (ptr+BitVec.ofNat 64 off).toNat+n≤ptr.toNat+1264
      rw [addr]; omega
    exact allocSafe h.inv owner sub (NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ sub tpGap)
      (Nat.le_trans sub.2 entire)
  have msp := A.heap.returns.2.1
  have atCall : ((a.wrap inner).heap args).call.rsp=Fdopen.childSlot inner := A.live.stack
  have initSP : word m.values 4=a.caller.rsp-88 := by
    rw [msp,atCall]
    change inner.rsp-48+8=a.caller.rsp-88; rw [sp]; bv_omega
  have stack (k : Nat) (hk : k≤2208) : HeapSafe H' a.tp (a.caller.rsp-BitVec.ofNat 64 k,8) :=
    h.windowSafe ⟨k,hk,by dsimp; omega,rfl⟩
  have childSlot : Fdopen.childSlot inner=a.caller.rsp-96 := by
    change inner.rsp-48=_; rw [sp]; bv_omega
  obtain ⟨ws,frame,allowed⟩ := finished.frame
  apply h.keptSafe (initOfAlloc h.inv owner) frame
  intro x hx
  rcases allowed x hx with (rfl|⟨j,rfl⟩)|inserted
  · simpa using safeField 0 232 (by decide) (by decide)
  · have eq : StackWords.slot ⟨m.values,m.store⟩ j=a.caller.rsp-BitVec.ofNat 64 (88+8*j.val) := by
      unfold StackWords.slot Call.rsp; rw [initSP,BitVec.sub_sub,BitVec.ofNat_add]; rfl
    rw [eq]; exact stack _ (by have := j.isLt; omega)
  · change x∈Fdopen.insertRanges inner ptr a.old at inserted
    simp only [Fdopen.insertRanges,empty,ite_true,List.append_nil,List.mem_cons,List.not_mem_nil,or_false,childSlot] at inserted
    rcases inserted with rfl|rfl|rfl|rfl|rfl|rfl
    · exact stack 96 (by decide)
    · rw [show a.caller.rsp-96-8=a.caller.rsp-104 by bv_omega]; exact stack 104 (by decide)
    · rw [show a.caller.rsp-96-16=a.caller.rsp-112 by bv_omega]; exact stack 112 (by decide)
    · rw [show a.caller.rsp-96-32=a.caller.rsp-128 by bv_omega]; exact stack 128 (by decide)
    · exact l.headSafe h.inv
    · exact safeField 112 8 (by decide) (by decide)

private theorem heapAfterOpen {a : Fopen.Context} {above tid o rs H'}
    (actual : Fopen.HeapAt a tid o rs H') (nonzero : word o.values 0≠0)
    (l : StdioLayout a.E a.tp a.caller.rsp 2208 above) (top : 8≤above) (empty : a.old=0)
    (old : HeapHere a.E a.H a.tp a.keep a.caller.mem a.caller.rsp 1120 above)
    (w : Window o.store a.caller.rsp 2208 above)
    (sub : ∀ x∈closeKeep a.caller.rsp above, x∈a.keep) :
    HeapHere a.E H' a.tp (closeKeep a.caller.rsp above) o.store a.caller.rsp 2208 above ∧
      (word o.values 0,allocationBytes)∈H'.allocs ∧ o.store.current=some tid := by
  cases actual with
  | denied _ _ no => exact (nonzero no).elim
  | failed _ _ _ _ _ _ _ no => exact (nonzero no).elim
  | @opened e m v inner mid ans H reply saved child _ ended nz result store =>
    obtain ⟨args,allocated,A,_,fail|done_⟩ := ended
    · exact (nz fail.1).elim
    obtain ⟨ws,fr,_⟩ := done_.frame
    have window : Window mid.store a.caller.rsp 2208 above := store ▸ w
    have near := heapAtFileMalloc l old (window.of_space fr.space.symm) A done_ sub
    have heap := heapAfterFileInit l top empty child.sp A done_ near
    rw [result,store]
    refine ⟨heap,done_.owned,?_⟩
    obtain ⟨k,opened,back⟩ := reply.result
    have cur : k.current=e.1.external.current := by
      rcases opened with ⟨_,_,rfl⟩|⟨_,_,_,_,_,rfl⟩ <;> rfl
    have ke {m n ws} (frame : KeptBytes m n ws) : n.current=m.current := by
      obtain ⟨_,rfl⟩ := frame.eq; rfl
    exact (ke fr).trans (A.heap.frame.kernel.current.trans ((ke (Fdopen.prefixFrame inner)).trans
      ((ke child.frame).trans (back.current.trans (cur.trans reply.current)))))

/-- The open and close calls share the reader's stack slot, 96 bytes below
its entry RSP. The larger close window fits the full reader reservation. -/
theorem AtEntry.closeLayout {c initial entryTid body s E H tp above phase tid}
    (entry : AtEntry c initial entryTid body s E H tp above phase tid)
    (full : Window c.mem c.rsp 2304 above)
    (foreign : FileHeap.Foreign E (c.rsp-BitVec.ofNat 64 2304) (2304+above))
    (below : 0x419000≤c.rsp.toNat-2304) : StdioLayout E tp (atFopen c).rsp 2208 (above+96) := by
  refine ⟨entry.layout.codeEq,entry.layout.text,entry.layout.rodata,entry.layout.dataSeg,entry.layout.tpEq,?_,?_⟩
  · change FileHeap.Foreign E (c.rsp-96-2208) (2208+(above+96))
    rw [BitVec.sub_sub,show (96:Ptr)+2208=2304 by decide,show 2208+(above+96)=2304+above by omega]
    exact foreign
  · change 0x419000≤(c.rsp-96).toNat-2208; have eq : (c.rsp-96).toNat=c.rsp.toNat-96 := full.at_ (k:=96) (by decide)
    rw [eq,Nat.sub_sub]; exact below

/-- The page ceiling paid by the single checkpoint FILE allocation. -/
structure FileCharge (initial returned : HeapState) : Prop where
  base : returned.dataBase=initial.dataBase
  pages : returned.dataPages≤initial.dataPages+Budget.need allocationBytes

/-- Charge the checkpoint FILE to the heap selected by its public return.
    A failed FILE allocation can still have spent pages inside malloc. -/
theorem fileAllowance {a : Fopen.Context} {tid o rs H} (seen : Fopen.HeapAt a tid o rs H) :
    H.dataBase=a.H.dataBase ∧ H.dataPages≤a.H.dataPages+Budget.need allocationBytes := by
  have allocation {inner mid J} (ended : Fdopen.EndAt (a.wrap inner) mid J) :
      J.dataBase=a.H.dataBase ∧ J.dataPages≤a.H.dataPages+Budget.need allocationBytes := by
    obtain ⟨v,_,actual,_⟩ := ended
    have charged := actual.heap.charge.1
    change J.dataPages≤a.H.dataPages+Budget.need (word v 7).toNat at charged
    rw [actual.live.di] at charged
    exact ⟨actual.heap.dataBase,charged⟩
  cases seen with
  | denied => exact ⟨rfl,Nat.le_add_right ..⟩
  | opened _ _ _ _ ended _ _ _ => exact allocation ended
  | failed _ _ _ _ ended _ _ _ => exact allocation ended

/-- A successful FILE creation also hands the actual post-malloc heap
and its full free scratch to the first checkpoint read. -/
theorem AtEntry.openedHeap {c initial entryTid body s E H tp above phase tid v m rs}
    (entry : AtEntry c initial entryTid body s E H tp above phase tid)
    (full : Window c.mem c.rsp 2304 above)
    (foreign : FileHeap.Foreign E (c.rsp-BitVec.ofNat 64 2304) (2304+above))
    (below : 0x419000≤c.rsp.toNat-2304)
    (opened : OpenedStream (openContext c initial entryTid body s E H tp (above+96) phase) tid v m rs)
    (nz : word v 0≠0) :
    let rsp := (atFopen c).rsp
    ∃ H', FileCharge H H' ∧ HeapHere E H' tp (closeKeep rsp (above+96)) m rsp 2208 (above+96) ∧
      (word v 0,allocationBytes)∈H'.allocs ∧ m.current=some tid ∧
      StdioInv s (FileHeap.owns H') [⟨word v 0,.checkpoint⟩] phase m := by
  let rsp := (atFopen c).rsp
  have w := (entry.openedWindow opened nz full foreign).lower (d:=96) (by decide)
  have layout := entry.closeLayout full foreign below
  obtain ⟨_,H',actual,stdio⟩ := opened
  obtain ⟨heap,own,cur⟩ := heapAfterOpen actual nz layout (by omega) rfl (openHeap entry.heap) w closeKeepOfOpen
  have charged := fileAllowance actual
  refine ⟨H',⟨charged.1,charged.2⟩,heap,own,cur,?_⟩
  change StdioInv s (FileHeap.owns H') (if word v 0=0 then [] else [⟨word v 0,.checkpoint⟩]) phase m at stdio
  rwa [ite_eq_right nz] at stdio

end ProvableZdr.Llama2c.ReadCheckpoint
