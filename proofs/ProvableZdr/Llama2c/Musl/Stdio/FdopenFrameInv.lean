import ProvableZdr.Llama2c.Musl.Stdio.FdopenRetained
import ProvableZdr.Llama2c.Musl.Stdio.HeapDistinct

namespace ProvableZdr.Llama2c.Musl.Stdio.Fdopen
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

structure Retained (a : Context) (ptr : Ptr) (len : Nat) : Prop where
  entry : ∀ w∈prefixRanges a.caller, Apart a.caller.mem ptr len w.1 w.2
  after_ : ∀ v m H o, Allocation a v m H → Finished a m H o → ∀ w, Allowed ⟨m.values,m.store⟩ (word o.values 0) w ∨
    w∈insertRanges a.caller (word o.values 0) a.old → Apart m.store ptr len w.1 w.2

structure View (a : Context) (o : Out) (H : Mallocng.HeapState) : Prop where
  actual : EndAt a o H
  perms : ∀ p n, FileHeap.Foreign a.E p n → Readable a.caller.mem p n → Readable o.store p n
  writes : ∀ p n, FileHeap.Foreign a.E p n → Writable code a.caller.mem p n → Writable code o.store p n
  live : ∀ p n, (p,n)∈H.allocs → Readable o.store p n ∧ Writable code o.store p n
  apart : ∀ p n q len, (p,n)∈H.allocs → FileHeap.Foreign a.E q len → q.toNat+len≤Memory.userLimit → Apart o.store p n q len
  separate : ∀ p n q len, (p,n)∈H.allocs → (q,len)∈H.allocs → p≠q → Apart o.store p n q len
  inj : AllInjective o.store
  tty : o.store.ttys=a.caller.mem.ttys
  descriptors : ∀ fd target, Mallocng.StaticTarget target → DescriptorIs a.caller.mem fd target → DescriptorIs o.store fd target
  fields : ∀ ptr len off bits, ((ptr,len)∈a.keep ∨ (ptr,len)∈a.H.allocs) → off+bits/8≤len →
    (ptr+BitVec.ofNat 64 off).toNat+bits/8≤Memory.userLimit → Retained a (ptr+BitVec.ofNat 64 off) (bits/8) →
    field o.store ptr off bits=field a.caller.mem ptr off bits

set_option maxRecDepth 8192 in
theorem EndAt.view {a o H} (actual : EndAt a o H) (original : ∀ v, OpenEntry.Live a.caller true v → ∃ k, Mallocng.HeapInv a.E k a.H)
    (codeEq : a.E.code=code) (instructions : ∀ x∈a.E.code, FileHeap.Foreign a.E x.1 1) :
    View a o H := by
  obtain ⟨v,m,A,result,ans⟩ := actual
  obtain ⟨_,pre⟩ := original v A.live
  have front := prefixFrame a.caller
  obtain ⟨_,initialMem⟩ := front.eq
  have after_ : ∃ ws, KeptBytes m.store o.store ws ∧ ∀ w∈ws, ∀ ptr len, Retained a ptr len → Apart m.store ptr len w.1 w.2 := by
    rcases ans with fail|new
    · refine ⟨[],?_,?_⟩
      · rw [fail.2.2]; exact KeptBytes.refl _ _
      · intros _ h; contradiction
    · obtain ⟨ws,frame,inside⟩ := new.frame
      exact ⟨ws,frame,fun w hw ptr len g => g.after_ v m H o A new w (inside w hw)⟩
  obtain ⟨ws,frame,sep⟩ := after_
  obtain ⟨_,last⟩ := frame.eq
  have tableEq : (a.heap v).call.mem.ttys=a.caller.mem.ttys := by change (StackWords.save _ _ _).ttys=_; rw [initialMem]
  refine ⟨⟨v,m,A,result,ans⟩,?_,?_,?_,?_,?_,A.heap.inj.of_space frame.space,?_,?_,?_⟩
  · intro p n f rd; exact frame.readable (FileHeap.foreignReadable pre A.heap f (front.readable rd))
  · intro p n f wr
    have hw := FileHeap.foreignWritable pre A.heap f (codeEq ▸ front.writable wr) instructions
    rw [codeEq] at hw; exact frame.writable hw
  · intro p n member
    obtain ⟨rd,wr⟩ := FileHeap.allocationAccess A.heap.inv member
    change Writable a.E.code m.store p n at wr; rw [codeEq] at wr; exact ⟨frame.readable rd,frame.writable wr⟩
  · intro p n q len own fixed low
    obtain ⟨reg,hr,_,lo,hi⟩ := FileHeap.allocationRegion A.heap.inv own
    obtain ⟨f,member,bottom,top⟩ := fixed
    have separate := A.heap.inv.1.regionsForeign reg hr f member
    change reg.base.toNat+reg.len≤f.1.toNat ∨ f.1.toNat+f.2≤reg.base.toNat at separate
    have bound := A.heap.inv.1.regionsLow reg hr
    apply Apart.of_space' frame.space (A.heap.inj.apart (by omega) low ?_)
    change p.toNat+n≤q.toNat ∨ q.toNat+len≤p.toNat; omega
  · intro p n q len hp hq ne
    have rp := (FileHeap.allocationAccess A.heap.inv hp).1
    have rq := (FileHeap.allocationAccess A.heap.inv hq).1
    exact Apart.of_space' frame.space (A.heap.inj.apart rp.1 rq.1 (FileHeap.allocationApart A.heap.inv hp hq ne))
  · rw [last]; exact A.heap.frame.ttys.trans tableEq
  · intro fd target static entry
    have h : DescriptorIs (a.heap v).call.mem fd target := by
      change DescriptorIs (StackWords.save _ _ _) fd target; rw [initialMem]; exact entry
    have d := FileHeap.descriptors A.heap.frame fd static h
    obtain ⟨t,e,f,table,slot,found,type⟩ := d
    rw [last]; exact ⟨t,e,f,table,slot,found,type⟩
  · intro p len off bits kept fits low g
    have eq : field m.store p off bits=field (a.heap v).call.mem p off bits := by
      rcases kept with foreign|live
      · exact FileHeap.fieldKept A.heap.keep foreign fits
      · exact FileHeap.fieldKept A.kept live fits
    exact (frame.load low (fun w hw => sep w hw _ _ g)).trans (eq.trans (front.load low g.entry))

end ProvableZdr.Llama2c.Musl.Stdio.Fdopen
