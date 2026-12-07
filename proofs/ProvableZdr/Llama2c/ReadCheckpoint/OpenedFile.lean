import ProvableZdr.Llama2c.ReadCheckpoint.StdioSites
import ProvableZdr.Llama2c.Musl.Stdio.FreadRegular

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

private theorem openedHeap {a tid o rs H} (h : Fopen.HeapAt a tid o rs H)
    (nonzero : word o.values 0 ≠ 0) :
    Fdopen.Opened o.store (word o.values 0) a.old a.kind ∧
      (word o.values 0,allocationBytes) ∈ H.allocs := by
  cases h with
  | denied _ _ no => exact (nonzero no).elim
  | failed _ _ _ _ _ _ _ no => exact (nonzero no).elim
  | opened _ _ _ _ actual nz result store =>
    rw [result,store]
    exact actual.opened nz

/-- Properties of the actual new allocation in the public return store.
After malloc, FILE initialization and list insertion preserve the mappings.
Its physical extent remains numerically separate from each foreign range. -/
structure OpenAllocation (E : HeapEnv) (m : KernelData) (p : Ptr) : Prop where
  read : Readable m p allocationBytes
  write : Writable E.code m p allocationBytes
  belowTask : p.toNat+allocationBytes≤AddressSpace.userAddressLimit
  injective : AllInjective m
  sys : HeapSys m
  apart : ∀ r : Range, FileHeap.Foreign E r.1 r.2 → NumDisjoint (p,allocationBytes) r

theorem allocationAfter {a tid o rs H} (h : Fopen.HeapAt a tid o rs H)
    (nonzero : word o.values 0 ≠ 0) : OpenAllocation a.E o.store (word o.values 0) := by
  cases h with
  | denied _ _ no => exact (nonzero no).elim
  | failed _ _ _ _ _ _ _ no => exact (nonzero no).elim
  | opened _ _ _ _ actual nz result store =>
    obtain ⟨args,allocated,A,_,fail|done_⟩ := actual
    · exact (nz fail.1).elim
    · obtain ⟨ws,frame,_⟩ := done_.frame
      obtain ⟨rd,wr⟩ := FileHeap.allocationAccess A.heap.inv done_.owned
      rw [result,store]
      exact ⟨frame.readable rd,frame.writable wr,A.heap.inv.1.allocBelowTaskSize done_.owned,
        A.heap.inj.of_space frame.space,A.heap.sys.of_kept frame,
        fun _ foreign => alloc_foreign A.heap.inv done_.owned foreign⟩

/-- An independent foreign window, including the larger frame needed by
fclose, survives a successful FILE allocation and list insertion. Its
center can be the reader or the enclosing transformer. -/
theorem openedWindow {a : Fopen.Context} {tid o rs H below above} (h : Fopen.HeapAt a tid o rs H)
    (nonzero : word o.values 0 ≠ 0)
    (here : HeapHere a.E a.H a.tp a.keep a.caller.mem a.caller.rsp below above)
    (depth : 1120 ≤ below) (top : 8 ≤ above) (codeEq : a.E.code=code)
    (instructions : ∀ x ∈ a.E.code, FileHeap.Foreign a.E x.1 1)
    {rsp lo hi} (w : Window a.caller.mem rsp lo hi)
    (foreign : FileHeap.Foreign a.E (rsp-BitVec.ofNat 64 lo) (lo+hi)) : Window o.store rsp lo hi := by
  cases h with
  | denied _ _ no => exact (nonzero no).elim
  | failed _ _ _ _ _ _ _ no => exact (nonzero no).elim
  | @opened e m v inner mid ans H r saved child _ actual nz result store =>
    have current := replyCurrent r
    have initial := fdopenHere here depth top current r saved child
    have f := StackWords.save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem
    have rcur : (Fopen.input a.caller).current=some tid := r.before.current.symm.trans r.current
    have view := (reply r rcur).1.mspace
    obtain ⟨args,allocated,A,_,fail|done_⟩ := actual
    · exact (nz fail.1).elim
    · obtain ⟨ws,frame,_⟩ := done_.frame
      have win := w.of_space ((Fdopen.prefixFrame inner).space.trans
        (child.frame.space.trans (view.trans f.space)))
      rw [store]
      exact (windowAfter A.heap initial.inv codeEq instructions win foreign).of_space frame.space

/-- The successful fopen at block 1 returns a singleton, freshly opened
checkpoint FILE with zero read cursors and the new allocation. -/
theorem OpenedStream.success {c initial entryTid body s E H tp above phase tid v m rs}
    (opened : OpenedStream (openContext c initial entryTid body s E H tp above phase) tid v m rs)
    (nonzero : word v 0 ≠ 0) :
    v[22].get 1 = 0 ∧ ∃ H', StdioInv s (FileHeap.owns H') [⟨word v 0,.checkpoint⟩] phase m ∧
      Fdopen.Opened m (word v 0) 0 .checkpoint ∧ (word v 0,allocationBytes) ∈ H'.allocs := by
  obtain ⟨⟨_,result⟩,H',actual,stdio⟩ := opened
  obtain ⟨newFile,owned⟩ := openedHeap actual nonzero
  refine ⟨result.df,H',?_,newFile,owned⟩
  change StdioInv s (FileHeap.owns H') (if word v 0 = 0 then [] else [⟨word v 0,.checkpoint⟩]) phase m at stdio
  rwa [ite_eq_right nonzero] at stdio

theorem OpenedStream.allocation {c initial entryTid body s E H tp above phase tid v m rs}
    (opened : OpenedStream (openContext c initial entryTid body s E H tp above phase) tid v m rs)
    (nonzero : word v 0 ≠ 0) : OpenAllocation E m (word v 0) := by
  obtain ⟨_,H',actual,_⟩ := opened
  exact allocationAfter actual nonzero

private theorem storeTimer {m k ws} (h : NoArmedTimer m) (fr : KeptBytes m k ws) : NoArmedTimer k := by
  obtain ⟨_,rfl⟩ := fr.eq
  exact h

theorem heapAtTimer {a tid o rs H} (h : Fopen.HeapAt a tid o rs H)
    (nz : word o.values 0 ≠ 0) (nt : NoArmedTimer a.caller.mem) : NoArmedTimer o.store := by
  cases h with
  | denied _ _ no => exact (nz no).elim
  | failed _ _ _ _ _ _ _ no => exact (nz no).elim
  | @opened e m v inner mid ans H r saved child _ actual nonzero _ store =>
    obtain ⟨k,ret,back⟩ := r.result
    have pre := storeTimer nt (StackWords.save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem)
    have returned := back.noArmedTimer (Fopen.quiet ret (r.before.noArmedTimer pre))
    have init := storeTimer (storeTimer returned child.frame) (Fdopen.prefixFrame inner)
    obtain ⟨args,allocated,A,_,fail|done_⟩ := actual
    · exact (nonzero fail.1).elim
    · obtain ⟨ws,frame,_⟩ := done_.frame
      rw [store]
      exact storeTimer (Fdopen.quietAfterHeap A.heap init) frame

theorem AtEntry.openedTimer {c initial entryTid body s E H tp above phase tid v m rs}
    (entry : AtEntry c initial entryTid body s E H tp above phase tid)
    (opened : OpenedStream (openContext c initial entryTid body s E H tp (above+96) phase) tid v m rs)
    (nz : word v 0 ≠ 0) : NoArmedTimer m := by
  obtain ⟨_,H',actual,_⟩ := opened
  exact heapAtTimer actual nz (storeTimer entry.timer (entryFrame c))

/-- Carry the reader's original stack window (or the outer transformer
window) through the prologue and all of a successful fopen. -/
theorem AtEntry.openedWindow {c initial entryTid body s E H tp above phase tid v m rs}
    (entry : AtEntry c initial entryTid body s E H tp above phase tid)
    (opened : OpenedStream (openContext c initial entryTid body s E H tp (above+96) phase) tid v m rs)
    (nonnull : word v 0≠0) {rsp lo hi} (w : Window c.mem rsp lo hi)
    (foreign : FileHeap.Foreign E (rsp-BitVec.ofNat 64 lo) (lo+hi)) : Window m rsp lo hi := by
  obtain ⟨_,H',actual,_⟩ := opened
  exact ReadCheckpoint.openedWindow actual nonnull (openHeap entry.heap) (Nat.le_refl 1120) (by omega)
    entry.layout.codeEq entry.layout.instructions (w.of_space (entryFrame c).space) foreign

/-- In the null branch, both kernel denial and failed FILE allocation
restore the empty open-file list. -/
theorem OpenedStream.failure {c initial entryTid body s E H tp above phase tid v m rs}
    (opened : OpenedStream (openContext c initial entryTid body s E H tp above phase) tid v m rs)
    (null : word v 0 = 0) : v[22].get 1=0 ∧ ∃ H', StdioInv s (FileHeap.owns H') [] phase m := by
  obtain ⟨⟨_,result⟩,H',_,stdio⟩ := opened
  refine ⟨result.df,H',?_⟩
  change StdioInv s (FileHeap.owns H') (if word v 0 = 0 then [] else [⟨word v 0,.checkpoint⟩]) phase m at stdio
  rwa [ite_eq_left null] at stdio

/-- The writable subrange of an independently retained foreign stack window
still has write permission after FILE allocation and insertion. -/
theorem AtEntry.openedWritable {c initial entryTid body s E H tp above phase tid v m rs p n rsp lo hi}
    (entry : AtEntry c initial entryTid body s E H tp above phase tid)
    (opened : OpenedStream (openContext c initial entryTid body s E H tp (above+96) phase) tid v m rs)
    (nz : word v 0≠0) (stack : Window c.mem rsp lo hi)
    (foreign : FileHeap.Foreign E (rsp-BitVec.ofNat 64 lo) (lo+hi))
    (inside : Within (p,n) (windowRange rsp lo hi)) (wr : Writable code c.mem p n) :
    Writable code m p n := by
  have len := wr.1
  have val : n<2^64 := by change p.toNat+n≤2^47 at len; omega
  have addr : (p+BitVec.ofNat 64 n).toNat=p.toNat+n := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt val,Nat.mod_eq_of_lt]
    change p.toNat+n≤2^47 at len; omega
  have base : p+BitVec.ofNat 64 n-BitVec.ofNat 64 n=p := by bv_omega
  have only : Window c.mem (p+BitVec.ofNat 64 n) n 0 := by
    refine ⟨by rw [addr]; omega,by rw [addr,Nat.add_zero]; exact len,?_,?_,stack.injective⟩
    · rw [base,Nat.add_zero]; exact stack.read.sub inside.1 inside.2
    · rw [base]; exact wr
  have small : FileHeap.Foreign E (p+BitVec.ofNat 64 n-BitVec.ofNat 64 n) (n+0) := by
    rw [base,Nat.add_zero]
    obtain ⟨r,hr,start,last⟩ := foreign
    exact ⟨r,hr,Nat.le_trans start inside.1,Nat.le_trans inside.2 last⟩
  simpa only [base] using (entry.openedWindow opened nz only small).write

end ProvableZdr.Llama2c.ReadCheckpoint
