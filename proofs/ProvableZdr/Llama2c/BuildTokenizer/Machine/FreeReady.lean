import ProvableZdr.Llama2c.BuildTokenizer.Machine.FreeFrame
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.HeapPre
import ProvableZdr.Llama2c.BuildTokenizer.FreeInitial

/-! Admission of each inner free inside `free_tokenizer` at main's teardown
call: the allocator's precondition from main's window, and the caller frame
after each free. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Llama2c.Calls
open Spec Composition Composition.Concrete ProvableZdr.Llama2c.Main.Cleanup Llama2c.RunState.ByteFrame Llama2c.BuildTokenizer.Free

set_option maxRecDepth 16000

/-- `free_tokenizer`'s plan at main's teardown call. The base of main's
locals is eight bytes above the callee's entry RSP. -/
noncomputable def freePlan (l : Launch) (c : Call) (H : HeapState) (t : Tables) (sorted : BitVec 64) : Plan where
  outer := c
  env := heapEnv l
  initial := H
  tables := t
  sorted := sorted
  tid := l.tid
  frame := FreeFrame l (c.rsp+8) c.mem

/-- Numeric and static facts at the call. -/
structure FreeSite (l : Launch) (c : Call) (t : Tables) (sorted : BitVec 64) : Prop where
  obj : word c.args 7 = c.rsp+8+368
  fs : word c.args 53 = 0x418078
  aligned : (c.rsp+8).toNat % 16 = 0
  stackBase : 0x419000 ≤ (c.rsp+8+968).toNat - 32712
  high : (c.rsp+8+968).toNat + 56 ≤ Memory.userLimit
  statics : Statics l (c.rsp+8)
  classifier : transformerField c.mem (c.rsp+8+80) 9 ≠ 0
  separate : ∀ i < 26, transformerField c.mem (c.rsp+8+80) i ≠ 0 →
    transformerField c.mem (c.rsp+8+80) i ≠ t.vocab ∧ transformerField c.mem (c.rsp+8+80) i ≠ t.scores ∧
    transformerField c.mem (c.rsp+8+80) i ≠ sorted ∧
    ∀ j < 32000, transformerField c.mem (c.rsp+8+80) i ≠ t.ptr c.mem j
  keepLow : ∀ r ∈ freeKeep (c.rsp+8) (ckptAt c.mem (c.rsp+8)), r.1.toNat+r.2 ≤ Memory.userLimit
  keepScratch : ∀ r ∈ freeKeep (c.rsp+8) (ckptAt c.mem (c.rsp+8)),
    NumDisjoint r (c.rsp+8+968-BitVec.ofNat 64 (1008+freeScratch), freeScratch+8)
  tailScratch : ∀ r ∈ objKeep (c.rsp+8) (ckptAt c.mem (c.rsp+8)),
    NumDisjoint r (c.rsp+8+968-BitVec.ofNat 64 (976+freeScratch), freeScratch)
  ret : c.ret.toNat < Memory.userLimit

private theorem childSp {c : Call} {v w : Regs} (r : word v 4 = c.rsp-24) (sp : word w 4 = word v 4-8) :
    word w 4 = c.rsp+8+968-BitVec.ofNat 64 1008 := by
  rw [sp,r]; bv_omega

/-- The freed pointer is never a transformer allocation. -/
theorem FreeSite.other {l c t sorted} (h : FreeSite l c t sorted) {H : HeapState} {i : Nat} (le : i ≤ 32002) (j : Nat) (hj : j < 26)
    (nz : transformerField c.mem (c.rsp+8+80) j ≠ 0) :
    transformerField c.mem (c.rsp+8+80) j ≠ (freePlan l c H t sorted).address i := by
  obtain ⟨v,s,q,pieces⟩ := h.separate j hj nz
  unfold Plan.address
  by_cases piece : i < 32000
  · rw [if_pos piece]; exact pieces i piece
  · rw [if_neg piece]
    by_cases a : i = 32000
    · rw [if_pos a]; exact v
    · rw [if_neg a]
      by_cases b : i = 32001
      · rw [if_pos b]; exact s
      · rw [if_neg b]; exact q

private theorem guardLow (a : Free.Site) : a.guard.toNat < Memory.userLimit := by
  cases a <;> decide

/-- Each inner free's admission from the caller frame at its call site. -/
theorem FreeSite.allocate {l c H₀ t sorted} (h : FreeSite l c t sorted) (a : Free.Site) (i : Nat) (v : Regs)
    (m : KernelData) (H : HeapState) (here : a.atIndex i) (d : State (freePlan l c H₀ t sorted) i m H)
    (r : RegsAt (freePlan l c H₀ t sorted) v) (index : a=.piece → word v 3=BitVec.ofNat 64 i)
    (w : Regs) (args : Passed a v w m) :
    ∃ hc, Free.HeapAt (freePlan l c H₀ t sorted) i H (a.child v w m) hc := by
  have fr : FreeFrame l (c.rsp+8) c.mem m H := d.live
  have rsp : word w 4 = c.rsp+8+968-BitVec.ofNat 64 1008 := childSp r.sp args.sp
  have q : word v 4-8 = c.rsp+8+968-BitVec.ofNat 64 1008 := args.sp ▸ rsp
  have win := fr.here.window
  have inWin : InWindow (c.rsp+8+968) 32712 56 (word v 4-8,8) := ⟨1008,by decide,(by show (8:Nat) ≤ 1008+56; decide),q⟩
  have push := KeptBytes.store m (word v 4-8) a.guard
  have errnoOut : Outside (c.rsp+8+968) 32712 56 (errnoAddr 0x418078) 4 :=
    ⟨by decide,.inl (Nat.le_trans (by decide : (errnoAddr (0x418078 : BitVec 64)).toNat+4 ≤ 0x419000) h.stackBase)⟩
  have withBank : HeapHere (heapEnv l) H 0x418078 (freeKeep (c.rsp+8) (ckptAt c.mem (c.rsp+8))) m (c.rsp+8+968) 32712 56 := by
    unfold freeKeep
    rw [show c.rsp+8-24 = c.rsp+8+968-BitVec.ofNat 64 992 by bv_omega]
    exact keepWindow fr.here (k:=992) (n:=24) (by decide) (by decide) (by decide) errnoOut
  have stored := withBank.kept push (fun x hx => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx; subst hx; exact inWin)
  have wr : Writable Img.code m (word v 4-8) 8 := q ▸ win.writeAt (k:=1008) (n:=8) (by decide) (by decide)
  obtain ⟨_,ptr⟩ := d.site r here index
  have low := win.low
  refine ⟨⟨a.child v w m,heapEnv l,H,0x418078,freeKeep (c.rsp+8) (ckptAt c.mem (c.rsp+8))⟩,rfl,rfl,rfl,?_,?_,?_,?_⟩
  · apply HeapHere.pre stored rfl (d:=a.child v w m) rfl (k:=1008) rsp (by decide) (by decide)
    · have rd : Readable (memStore m (word v 4-8) a.guard) (word v 4-8) 8 :=
        push.readable (q ▸ win.readAt (k:=1008) (n:=8) (by decide) (by decide))
      have val : memLoad (memStore m (word v 4-8) a.guard) (word v 4-8) 64 = a.guard :=
        memLoad_memStore_kernel Img.image.code m _ (by decide) (by decide) _ wr
      refine ⟨?_,?_⟩
      · change Readable _ (word w 4) 8; rw [args.sp]; exact rd
      · change (memLoad (memStore m (word v 4-8) a.guard) (word w 4) 64).toNat < _
        rw [args.sp,val]; exact guardLow a
    · exact (congrArg (Value.get 64) (args.kept.get 53 (by decide) (by decide))).trans
        ((congrArg Prod.fst r.controls).trans h.fs)
    · exact (congrArg (fun z : Value => z.get 1) (args.kept.get 22 (by decide) (by decide))).trans r.df
    · change (word w 4).toNat % 16 = 8
      rw [rsp]; have := h.aligned; have := h.stackBase; bv_omega
    · exact errnoOut
    · intro n hn; cases hn
    · intro x hx
      exact NumDisjoint.within (show Within x x from ⟨Nat.le_refl _,Nat.le_refl _⟩)
        (show Within (c.rsp+8+968-BitVec.ofNat 64 (1008+freeScratch),freeScratch)
          (c.rsp+8+968-BitVec.ofNat 64 (1008+freeScratch),freeScratch+8) from ⟨Nat.le_refl _,by dsimp only; omega⟩)
        (h.keepScratch x hx)
  · change (word c.args 7,32) ∈ freeKeep (c.rsp+8) (ckptAt c.mem (c.rsp+8))
    rw [h.obj]; exact List.mem_cons_of_mem _ List.mem_cons_self
  · change (c.rsp-16,24) ∈ freeKeep (c.rsp+8) (ckptAt c.mem (c.rsp+8))
    rw [show c.rsp-16 = c.rsp+8-24 by bv_omega]; exact List.mem_cons_self
  · intro o H' post allocs kept
    have objLow : ∀ r ∈ objKeep (c.rsp+8) (ckptAt c.mem (c.rsp+8)), r.1.toNat+r.2 ≤ Memory.userLimit :=
      fun r hr => h.keepLow r (List.mem_cons_of_mem _ hr)
    have qApart : ∀ r ∈ objKeep (c.rsp+8) (ckptAt c.mem (c.rsp+8)), NumDisjoint r (word v 4-8,8) := by
      intro r hr
      have dj := h.keepScratch r (List.mem_cons_of_mem _ hr)
      rw [q]
      refine NumDisjoint.within (show Within r r from ⟨Nat.le_refl _,Nat.le_refl _⟩) ?_ dj
      unfold Within; dsimp only
      rw [win.at_ (k:=1008) (by decide),win.at_ (k:=1008+freeScratch) (by unfold freeScratch; decide)]
      unfold freeScratch; omega
    have bound : i ≤ 32002 := by cases a <;> simp only [Free.Site.atIndex] at here <;> omega
    exact FreeFrame.afterFree fr h.statics h.classifier h.stackBase push
      (fun x hx => by simp only [List.mem_cons,List.not_mem_nil,or_false] at hx; subst hx; exact inWin)
      (fun r hr x hx => by simp only [List.mem_cons,List.not_mem_nil,or_false] at hx; subst hx; exact qApart r hr)
      objLow (hc:=⟨a.child v w m,heapEnv l,H,0x418078,freeKeep (c.rsp+8) (ckptAt c.mem (c.rsp+8))⟩) rfl rfl rfl rfl
      (freeScratchFloor win h.stackBase (offset:=1008) (by decide) rsp)
      stored (fun r hr => List.mem_cons_of_mem _ hr) post allocs (fun j hj nz => by
        change _ ≠ word w 7
        rw [args.pointer,ptr]; exact h.other (H:=H₀) bound j hj nz)

/-- The guard push of each inner call is apart from the object, the caller
saves and the still-needed vocabulary table. -/
theorem FreeSite.push {l c H₀ t sorted} (h : FreeSite l c t sorted) (i : Nat) (v : Regs)
    (m : KernelData) (H : HeapState) (d : State (freePlan l c H₀ t sorted) i m H)
    (r : RegsAt (freePlan l c H₀ t sorted) v) (vocab : i < 32000 → (t.vocab,256000) ∈ H.allocs) :
    Writable Img.image.code m (word v 4-8) 8 ∧ GuardApart (freePlan l c H₀ t sorted) i m (word v 4-8) := by
  have fr : FreeFrame l (c.rsp+8) c.mem m H := d.live
  have win := fr.here.window
  have q : word v 4-8 = c.rsp+8+968-BitVec.ofNat 64 1008 := by
    rw [r.sp]; change c.rsp-24-8 = _; bv_omega
  have qn : (word v 4-8).toNat = (c.rsp+8+968).toNat-1008 := by rw [q]; exact win.at_ (by decide)
  have low := win.low; have high := win.high
  refine ⟨q ▸ win.writeAt (k:=1008) (n:=8) (by decide) (by decide),?_,?_,?_⟩
  · change Apart m (word c.args 7) 32 _ 8
    rw [h.obj]
    have on : (c.rsp+8+368).toNat = (c.rsp+8+968).toNat-600 := by
      have e := win.at_ (k:=600) (by decide)
      rwa [show c.rsp+8+968-BitVec.ofNat 64 600 = c.rsp+8+368 by bv_omega] at e
    exact win.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
  · change Apart m (c.rsp-16) 24 _ 8
    have bn : (c.rsp-16).toNat = (c.rsp+8+968).toNat-992 := by
      have e := win.at_ (k:=992) (by decide)
      rwa [show c.rsp+8+968-BitVec.ofNat 64 992 = c.rsp-16 by bv_omega] at e
    exact win.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
  · intro hi
    change Apart m t.vocab 256000 _ 8
    have mem := vocab hi
    obtain ⟨rg,inRg,_,lo,up⟩ := FileHeap.allocationRegion fr.here.inv mem
    have readable := (FileHeap.allocationAccess fr.here.inv mem).1
    have inW := HeapHere.within win (x:=(word v 4-8,8)) ⟨1008,by decide,(by show (8:Nat) ≤ 1008+56; decide),q⟩
    have dj : NumDisjoint (t.vocab,256000) (word v 4-8,8) :=
      NumDisjoint.within (show Within (t.vocab,256000) rg.range from ⟨lo,up⟩) inW (fr.here.stackOff.regions rg inRg)
    exact win.injective.apart readable.1 (by omega) dj

/-- The tail jump to free with the sorted index: main's return word is the
callee's, and only the object and main's ranges are kept. -/
theorem FreeSite.finalCall {l c H₀ t sorted} (h : FreeSite l c t sorted) (v : Regs) (m : KernelData) (H : HeapState)
    (d : State (freePlan l c H₀ t sorted) 32002 m H) (r : RegsAt (freePlan l c H₀ t sorted) v) (w : Regs)
    (args : TailArgs c sorted w m) :
    ∃ hc, TailHeapAt (freePlan l c H₀ t sorted) H ⟨w,m⟩ hc := by
  have fr : FreeFrame l (c.rsp+8) c.mem m H := d.live
  have win := fr.here.window
  have low := win.low
  have rsp : word w 4 = c.rsp+8+968-BitVec.ofNat 64 976 := by rw [args.sp]; bv_omega
  have errnoOut : Outside (c.rsp+8+968) 32712 56 (errnoAddr 0x418078) 4 :=
    ⟨by decide,.inl (Nat.le_trans (by decide : (errnoAddr (0x418078 : BitVec 64)).toNat+4 ≤ 0x419000) h.stackBase)⟩
  refine ⟨⟨⟨w,m⟩,heapEnv l,H,0x418078,objKeep (c.rsp+8) (ckptAt c.mem (c.rsp+8))⟩,rfl,rfl,rfl,?_,?_,?_⟩
  · apply HeapHere.pre fr.here rfl (d:=⟨w,m⟩) rfl (k:=976) rsp (by decide) (by decide)
    · refine ⟨?_,?_⟩
      · change Readable m (word w 4) 8; rw [rsp]; exact win.readAt (k:=976) (n:=8) (by decide) (by decide)
      · have e := args.ret; change memLoad m (word w 4) 64 = c.ret at e
        change (memLoad m (word w 4) 64).toNat < _; rw [e]; exact h.ret
    · exact (congrArg Prod.fst args.saved.2.2.2.2.2.2).trans h.fs
    · exact args.df
    · change (word w 4).toNat % 16 = 8
      rw [rsp]; have := h.aligned; have := h.stackBase; bv_omega
    · exact errnoOut
    · intro n hn; cases hn
    · exact h.tailScratch
  · change (word c.args 7,32) ∈ objKeep (c.rsp+8) (ckptAt c.mem (c.rsp+8))
    rw [h.obj]; exact List.mem_cons_self
  · intro o H' post allocs kept
    have objLow : ∀ r ∈ objKeep (c.rsp+8) (ckptAt c.mem (c.rsp+8)), r.1.toNat+r.2 ≤ Memory.userLimit :=
      fun r hr => h.keepLow r (List.mem_cons_of_mem _ hr)
    exact FreeFrame.afterFree fr h.statics h.classifier h.stackBase (KeptBytes.refl m []) (fun _ hx => nomatch hx)
      (fun _ _ _ hx => nomatch hx) objLow
      (hc:=⟨⟨w,m⟩,heapEnv l,H,0x418078,objKeep (c.rsp+8) (ckptAt c.mem (c.rsp+8))⟩) rfl rfl rfl rfl
      (freeScratchFloor win h.stackBase (offset:=976) (by decide) rsp)
      fr.here (fun _ hr => hr) post allocs (fun j hj nz => by
        change _ ≠ word w 7
        rw [args.ptr]; exact (h.separate j hj nz).2.2.1)

/-- `free_tokenizer`'s entry facts at main's teardown call, all in terms of
the call's own registers and memory. -/
structure FreeEntry (l : Launch) (c : Call) (H : HeapState) (t : Tables) (sorted : BitVec 64) : Prop where
  site : FreeSite l c t sorted
  here : HeapHere (heapEnv l) H 0x418078 (objKeep (c.rsp+8) (ckptAt c.mem (c.rsp+8))) c.mem (c.rsp+8+968) 32712 56
  current : c.mem.current = some l.tid
  df : c.args[22].get 1 = 0
  table : memLoad c.mem (c.rsp+8+368) 64 = t.vocab
  scores : memLoad c.mem (c.rsp+8+368+8) 64 = t.scores
  sortedCell : memLoad c.mem (c.rsp+8+368+16) 64 = sorted
  count : memLoad c.mem (c.rsp+8+368+24) 32 = 32000
  records : Records t H c.mem 32000
  index : sorted = 0 ∨ (sorted,512000) ∈ H.allocs
  owns : ∀ i < 26, transformerField c.mem (c.rsp+8+80) i = 0 ∨
    ∃ n, (transformerField c.mem (c.rsp+8+80) i,n) ∈ H.allocs

private theorem atWin {m : KernelData} {top : BitVec 64} (w : Window m top 32712 56) {k : Nat} (hk : k ≤ 32712)
    {x : BitVec 64} (e : top-BitVec.ofNat 64 k = x) : x.toNat = top.toNat-k := e ▸ w.at_ hk

theorem FreeEntry.ready {l c H t sorted} (h : FreeEntry l c H t sorted) : Ready (freePlan l c H t sorted) := by
  have win := h.here.window
  have low := win.low; have high := win.high
  have objAt := atWin win (k:=600) (x:=c.rsp+8+368) (by decide) (by bv_omega)
  have bankAt := atWin win (k:=992) (x:=c.rsp-16) (by decide) (by bv_omega)
  have bpAt := atWin win (k:=984) (x:=c.rsp-8) (by decide) (by bv_omega)
  have objRead : Readable c.mem (c.rsp+8+368) 544 := by
    have r := win.readAt (k:=600) (n:=544) (by decide) (by decide)
    rwa [show c.rsp+8+968-BitVec.ofNat 64 600 = c.rsp+8+368 by bv_omega] at r
  have alloc : Allocations (freePlan l c H t sorted) := ⟨h.here.inv,h.records,h.index⟩
  have vocabApart (q : BitVec 64) (qn : q.toNat+8 ≤ (c.rsp+8+968).toNat+56) (ql : (c.rsp+8+968).toNat-32712 ≤ q.toNat) :
      Apart c.mem t.vocab 256000 q 8 := by
    obtain ⟨rg,inRg,_,lo,up⟩ := FileHeap.allocationRegion h.here.inv h.records.vocab
    have readable := (FileHeap.allocationAccess h.here.inv h.records.vocab).1
    have inW : Within (q,8) (windowRange (c.rsp+8+968) 32712 56) := by
      unfold Within windowRange; dsimp only; rw [win.base]; omega
    exact win.injective.apart readable.1 (by omega)
      (NumDisjoint.within (show Within (t.vocab,256000) rg.range from ⟨lo,up⟩) inW (h.here.stackOff.regions rg inRg))
  have area : InitialArea (freePlan l c H t sorted) := by
    have saved := savedFrame c
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,win.injective,?_,?_,?_⟩
    · change Readable c.mem (word c.args 7) 544; rw [h.site.obj]; exact objRead
    · change memLoad c.mem (word c.args 7) 64 = t.vocab; rw [h.site.obj]; exact h.table
    · change memLoad c.mem (word c.args 7+8) 64 = t.scores; rw [h.site.obj]; exact h.scores
    · change memLoad c.mem (word c.args 7+16) 64 = sorted; rw [h.site.obj]; exact h.sortedCell
    · change memLoad c.mem (word c.args 7+24) 32 = 32000; rw [h.site.obj]; exact h.count
    · have r := win.readAt (k:=992) (n:=24) (by decide) (by decide)
      rwa [show c.rsp+8+968-BitVec.ofNat 64 992 = c.rsp-16 by bv_omega] at r
    · have r := win.writeAt (k:=992) (n:=8) (by decide) (by decide)
      rwa [show c.rsp+8+968-BitVec.ofNat 64 992 = c.rsp-16 by bv_omega] at r
    · have r := win.writeAt (k:=984) (n:=8) (by decide) (by decide)
      rwa [show c.rsp+8+968-BitVec.ofNat 64 984 = c.rsp-8 by bv_omega] at r
    · intro r hr
      change Apart c.mem (word c.args 7) 544 r.1 r.2; rw [h.site.obj]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl
      · show Apart c.mem (c.rsp+8+368) 544 (c.rsp-8) 8
        exact win.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
      · show Apart c.mem (c.rsp+8+368) 544 (c.rsp-16) 8
        exact win.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
    · intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl
      · show Apart c.mem t.vocab 256000 (c.rsp-8) 8
        exact vocabApart _ (by omega) (by omega)
      · show Apart c.mem t.vocab 256000 (c.rsp-16) 8
        exact vocabApart _ (by omega) (by omega)
    · change FreeFrame l (c.rsp+8) c.mem (saves c) H
      have inside : ∀ x ∈ [(c.rsp-8,8),(c.rsp-16,8)], InWindow (c.rsp+8+968) 32712 56 x := by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl
        · exact ⟨984,by decide,(by show (8:Nat) ≤ 984+56; decide),by bv_omega⟩
        · exact ⟨992,by decide,(by show (8:Nat) ≤ 992+56; decide),by bv_omega⟩
      refine ⟨h.here.kept saved inside,?_,h.owns,keptImageInWindow win h.site.stackBase saved inside⟩
      apply keptApart saved win.injective (fun r hr => h.site.keepLow r (List.mem_cons_of_mem _ hr))
        (fun w hw => (HeapHere.offWindow h.here.stackOff win (inside w hw)).low)
      intro r hr x hx
      have dj := h.site.tailScratch r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      have tl := atWin win (k:=976+freeScratch) (x:=c.rsp+8+968-BitVec.ofNat 64 (976+freeScratch))
        (by unfold freeScratch; decide) rfl
      unfold freeScratch at tl dj
      rcases hx with rfl|rfl
      · refine NumDisjoint.within (show Within r r from ⟨Nat.le_refl _,Nat.le_refl _⟩) ?_ dj
        unfold Within; dsimp only; omega
      · refine NumDisjoint.within (show Within r r from ⟨Nat.le_refl _,Nat.le_refl _⟩) ?_ dj
        unfold Within; dsimp only; omega
  obtain ⟨entry,initial⟩ := area.admits alloc
  refine ⟨h.current,h.df,entry,initial,alloc,?_,?_,?_⟩
  · intro a i v m H' here d r
    exact h.site.push i v m H' d r (fun hi => d.allocs ▸ alloc.vocab (Nat.le_of_lt hi))
  · intro a i v m H' here d r index w args
    exact h.site.allocate a i v m H' here d r index w args
  · intro v m H' d r w args
    exact h.site.finalCall v m H' d r w args

end ProvableZdr.Llama2c.BuildTokenizer.Machine
