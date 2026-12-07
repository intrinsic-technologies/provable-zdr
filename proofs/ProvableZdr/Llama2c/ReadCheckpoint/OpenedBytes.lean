import ProvableZdr.Llama2c.ReadCheckpoint.OpenedFile
import ProvableZdr.Llama2c.ReadCheckpoint.HeaderSource

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng

/-- Once malloc returns, __fdopen only writes within the new FILE, at
the empty list head, or below the enclosing fopen's stack pointer. -/
theorem fdopenFinishRanges {a : Fopen.Context} {inner v m H o}
    (sp : inner.rsp=a.caller.rsp-48) (empty : a.old=0)
    (alloc : Fdopen.Allocation (a.wrap inner) v m H) (done_ : Fdopen.Finished (a.wrap inner) m H o) :
    ∃ ws, KeptBytes m.store o.store ws ∧ ∀ r∈ws,
      Within r (word o.values 0,allocationBytes) ∨ r=(ListAdd.head,8) ∨
      ∃ k : Nat, 8≤k ∧ k≤128 ∧ r=(a.caller.rsp-BitVec.ofNat 64 k,8) := by
  have mallocSp : word m.values 4=a.caller.rsp-BitVec.ofNat 64 88 := by
    rw [alloc.heap.returns.2.1]
    change word v 4+8=_
    rw [alloc.live.stack,Window.slot_eq inner sp]
    change a.caller.rsp-48-48+8=a.caller.rsp-88
    bv_omega
  obtain ⟨ws,fr,ranges⟩ := done_.frame
  refine ⟨ws,fr,fun r hr => ?_⟩
  rcases ranges r hr with (rfl|⟨i,rfl⟩)|ins
  · exact .inl ⟨Nat.le_refl _,Nat.add_le_add_left (by decide : 232≤allocationBytes) _⟩
  · refine .inr (.inr ⟨88+8*i.val,by omega,by have := i.isLt; omega,?_⟩)
    rw [Window.slot_eq (⟨m.values,m.store⟩ : Call) mallocSp i,BitVec.sub_sub,BitVec.ofNat_add]
  · change r ∈ Fdopen.insertRanges inner (word o.values 0) a.old at ins
    have cs : Fdopen.childSlot inner = a.caller.rsp-96 := by
      show StackWords.slot inner (6 : Fdopen.Slot)=_
      rw [Window.slot_eq inner sp,BitVec.sub_sub]; rfl
    simp only [Fdopen.insertRanges,empty,↓reduceIte,List.append_nil,List.mem_cons,List.not_mem_nil,or_false,cs] at ins
    rcases ins with rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inr (.inr ⟨96,by decide,by decide,rfl⟩)
    · exact .inr (.inr ⟨104,by decide,by decide,by rw [BitVec.sub_sub]; rfl⟩)
    · exact .inr (.inr ⟨112,by decide,by decide,by rw [BitVec.sub_sub]; rfl⟩)
    · exact .inr (.inr ⟨128,by decide,by decide,by rw [BitVec.sub_sub]; rfl⟩)
    · exact .inr (.inl rfl)
    · have low := (FileHeap.allocationAccess alloc.heap.inv done_.owned).1.1
      have eq : (word o.values 0+112).toNat=(word o.values 0).toNat+112 :=
        toNat_add_ofNat low (by decide)
      apply Or.inl
      change (word o.values 0).toNat≤(word o.values 0+112).toNat ∧
        (word o.values 0+112).toNat+8≤(word o.values 0).toNat+1264
      rw [eq]; omega

private theorem keptTree {m k ws} (fr : KeptBytes m k ws) : k.fileSystem=m.fileSystem := by
  obtain ⟨_,rfl⟩ := fr.eq; rfl

private theorem imageAtMalloc {reader : Call} {a : Fopen.Context} {tid e v m inner}
    (caller : a.caller=atFopen reader) {above file pages bytes}
    (win : Window reader.mem reader.rsp 1216 above) (sys : HeapSys reader.mem)
    (image : FileImage reader.mem file pages bytes)
    (r : Fopen.Reply a tid e (Fopen.fd a.token) m) (saved : Fopen.Saved a.caller v)
    (child : Fopen.Child a.caller inner (Fopen.spilled v m) a.token) :
    FileImage (OpenEntry.callMem inner true) file pages bytes ∧
      (OpenEntry.callMem inner true).fileSystem=reader.mem.fileSystem := by
  have fr := entryFrame reader
  have init := image.kept fr sys.files (by
    intro x member
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp member
    have bounds : ∀ z ∈ entryOffsets, 8≤z ∧ z≤96 := by decide
    obtain ⟨bot,top⟩ := bounds k hk
    exact win.writeAt (by omega) bot)
  have old : a.caller.mem=entryStore reader := caller ▸ rfl
  have sp : a.caller.rsp=reader.rsp-BitVec.ofNat 64 96 := caller ▸ rfl
  have w := win.of_space (old ▸ fr.space)
  have spills := StackWords.save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem
  have hs : HeapSys a.caller.mem := old ▸ sys.of_kept fr
  have input : FileImage (Fopen.input a.caller) file pages bytes := (show FileImage a.caller.mem file pages bytes from old ▸ init).kept spills hs.files (by
    intro x hx
    obtain ⟨⟨i,z⟩,_,rfl⟩ := List.mem_map.mp hx
    change Writable code _ (StackWords.slot a.caller i) 8
    rw [Window.slot_eq a.caller sp i,BitVec.sub_sub,←BitVec.ofNat_add]
    exact w.writeAt (by have := i.isLt; omega) (by omega))
  have same := reply r (r.before.current.symm.trans r.current)
  have replyImage := input.preserve same.1.files (fun _ _ _ _ => congrArg (fun b : BackingStore => b.read _ _) same.1.backing)
  have inputSys := hs.of_kept spills
  have replySys := same.1.heapSys inputSys (same.2.1 inputSys.ready) same.2.2
  have win2 := w.of_space (same.1.mspace.trans spills.space)
  have link : word v 4-8=a.caller.rsp-48 := by
    rw [saved.sp]; change a.caller.rsp-40-8=a.caller.rsp-48; bv_omega
  have childImg := replyImage.kept child.frame replySys.files (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|rest
    · change Writable code _ (word v 4-8) 8
      rw [link,sp,BitVec.sub_sub]; exact win2.writeAt (k:=144) (by decide) (by decide)
    · obtain rfl := List.mem_singleton.mp rest
      change Writable code _ (a.caller.rsp-48) 8
      rw [sp,BitVec.sub_sub]; exact win2.writeAt (k:=144) (by decide) (by decide))
  refine ⟨?_,(keptTree (Fdopen.prefixFrame inner)).trans ((keptTree child.frame).trans (same.1.files.trans
    ((keptTree spills).trans ((congrArg KernelData.fileSystem old).trans (keptTree fr)))))⟩
  apply childImg.kept (Fdopen.prefixFrame inner) (replySys.of_kept child.frame).files
  intro x hx
  obtain ⟨⟨i,z⟩,_,rfl⟩ := List.mem_map.mp hx
  have isp : inner.rsp=reader.rsp-BitVec.ofNat 64 144 := by
    change inner.rsp=_; rw [child.sp]; change a.caller.rsp-48=_; rw [sp,BitVec.sub_sub]; rfl
  change Writable code _ (StackWords.slot inner i) 8
  rw [Window.slot_eq inner isp i,BitVec.sub_sub,←BitVec.ofNat_add]
  exact (win2.of_space child.frame.space).writeAt (by have := i.isLt; omega) (by omega)

private theorem bytesAfterOpen {a : Fopen.Context} {tid o rs H reader above file pages bytes}
    (observed : Fopen.HeapAt a tid o rs H) (nz : word o.values 0≠0)
    (caller : a.caller=atFopen reader) (empty : a.old=0)
    (geo : StdioLayout a.E a.tp a.caller.rsp 1120 (above+96))
    (sys : HeapSys reader.mem) (initial : Window reader.mem reader.rsp 1216 above)
    (win : Window o.store a.caller.rsp 1120 (above+96))
    (head : Writable code o.store ListAdd.head 8) (image : FileImage reader.mem file pages bytes) :
    FileImage o.store file pages bytes ∧ o.store.fileSystem=reader.mem.fileSystem ∧ ErrnoOk a.E o.store a.tp := by
  cases observed with
  | denied _ _ no => exact (nz no).elim
  | failed _ _ _ _ _ _ _ no => exact (nz no).elim
  | @opened e m v inner mid ans H r saved child _ ended nonzero _ store =>
    obtain ⟨args,allocated,A,_,fail|done_⟩ := ended
    · exact (nonzero fail.1).elim
    rw [store] at head win ⊢
    obtain ⟨atHeap,tree⟩ := imageAtMalloc caller initial sys image r saved child
    have after := FileImage.afterHeap (c:=((a.wrap inner).heap args)) atHeap A.heap
    obtain ⟨ws,fr,where_⟩ := fdopenFinishRanges child.sp empty A done_
    have stack := win.of_space fr.space.symm
    have header := (FileHeap.allocationAccess A.heap.inv done_.owned).2
    change Writable a.E.code allocated.store (word mid.values 0) allocationBytes at header
    rw [geo.codeEq] at header
    have list : Writable code allocated.store ListAdd.head 8 :=
      ⟨head.1,Accessible.of_space' fr.space.symm head.2.1,fun x hx => Apart.of_space' fr.space.symm (head.2.2 x hx)⟩
    have tp := A.heap.errno
    change ErrnoOk a.E allocated.store a.tp at tp
    have tpForeign : FileHeap.Foreign a.E a.tp 8 := by
      rw [geo.tpEq]; exact ⟨_,geo.dataSeg,by decide,by decide⟩
    have gap := (alloc_foreign A.heap.inv done_.owned tpForeign).symm
    have tlsOut : Outside a.caller.rsp 1120 (above+96) a.tp 8 := by
      rw [geo.tpEq]
      exact ⟨by decide,.inl (Nat.le_trans (by decide : (0x418078 : Ptr).toNat+8≤0x419000) geo.stackBase)⟩
    have each (x : Range) (hx : x∈ws) :
        Writable code allocated.store x.1 x.2 ∧ Apart allocated.store a.tp 8 x.1 x.2 := by
      rcases where_ x hx with part|rfl|⟨k,lo,hi,rfl⟩
      · have wr := header.sub part.1 part.2
        exact ⟨wr,A.heap.inj.apart tp.1.1 wr.1 (NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ part gap)⟩
      · exact ⟨list,A.heap.inj.apart tp.1.1 list.1 (by rw [geo.tpEq]; unfold NumDisjoint; decide)⟩
      · exact ⟨stack.writeAt (by omega) lo,stack.outApart tlsOut ⟨k,by omega,by dsimp; omega,rfl⟩⟩
    exact ⟨after.kept fr A.heap.sys.files (fun x hx => (each x hx).1),
      (keptTree fr).trans (A.heap.frame.files.1.trans tree),fr.readable tp.1,
      (fr.load tp.1.1 (fun x hx => (each x hx).2)).trans tp.2.1,fr.readable tp.2.2.1,fr.writable tp.2.2.2⟩

/-- The release inode's bytes and the TLS self pointer survive the reader
prologue, open syscall, malloc, FILE initialization and list insertion. -/
theorem AtEntry.openedBytes {c initial entryTid body s E H tp above phase tid v m rs file pages bytes}
    (entry : AtEntry c initial entryTid body s E H tp above phase tid)
    (opened : OpenedStream (openContext c initial entryTid body s E H tp (above+96) phase) tid v m rs)
    (nonzero : word v 0≠0) (image : FileImage c.mem file pages bytes) :
    FileImage m file pages bytes ∧ m.fileSystem=c.mem.fileSystem ∧ ErrnoOk E m tp := by
  obtain ⟨_,_,stdio,_,_⟩ := opened.success nonzero
  obtain ⟨_,H',observed,_⟩ := opened
  have geo := openLayout entry.layout entry.heap.window
  have win := ReadCheckpoint.openedWindow observed nonzero (openHeap entry.heap) (Nat.le_refl 1120) (by omega)
    geo.codeEq geo.instructions (openHeap entry.heap).window geo.stackForeign
  exact bytesAfterOpen observed nonzero rfl rfl geo entry.heap.sys entry.heap.window win stdio.listHead.2 image

end ProvableZdr.Llama2c.ReadCheckpoint
