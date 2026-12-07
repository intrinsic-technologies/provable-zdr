import ProvableZdr.Llama2c.ReadCheckpoint.OpenedHeapInv
import ProvableZdr.Llama2c.Calls.AfterMalloc

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng
set_option maxRecDepth 6000

theorem fopenKeepAfterAtLeastOne {a tid o rs H} (h : Fopen.HeapAt a tid o rs H) (nz : word o.values 0≠0)
    {r : Range} (keep : r∈a.keep) :
    (∀ region∈H.regions,NumDisjoint (keepRange r) region.range) ∧ Readable o.store r.1 (max 1 r.2) := by
  cases h with
  | denied _ _ no => exact (nz no).elim
  | failed _ _ _ _ _ _ _ no => exact (nz no).elim
  | opened _ _ _ _ actual nonzero _ store =>
    obtain ⟨_,_,A,_,fail|done_⟩ := actual
    · exact (nonzero fail.1).elim
    obtain ⟨_,fr,_⟩ := done_.frame
    have kept := A.heap.keepAfterAtLeastOne r keep
    exact ⟨kept.1,store ▸ fr.readable kept.2⟩

theorem fopenKeepAfter {a tid o rs H} (h : Fopen.HeapAt a tid o rs H) (nz : word o.values 0≠0)
    {r : Range} (keep : r∈a.keep) :
    (∀ region∈H.regions,NumDisjoint r region.range) ∧ Readable o.store r.1 r.2 := by
  obtain ⟨off,rd⟩ := fopenKeepAfterAtLeastOne h nz keep
  exact ⟨fun region hr => keepRange_apart (off region hr),rd.sub (Nat.le_refl _) (by omega)⟩

/-- Callee spills, the open syscall, FILE allocation, and list insertion
    preserve the words of the retained caller frame above the guard. -/
theorem fopenCallerLoad {a tid o rs H top off bits} (h : Fopen.HeapAt a tid o rs H) (nz : word o.values 0≠0)
    (empty : a.old=0) (geo : StdioLayout a.E a.tp a.caller.rsp 1120 top)
    (start : Window a.caller.mem a.caller.rsp 1120 top) (finish : Window o.store a.caller.rsp 1120 top)
    (keep : (a.caller.rsp,top)∈a.keep) (above : 8≤off) (pos : 0<bits/8) (fits : off+bits/8≤top) :
    let ptr := a.caller.rsp+BitVec.ofNat 64 off
    memLoad o.store ptr bits=memLoad a.caller.mem ptr bits := by
  let ptr := a.caller.rsp+BitVec.ofNat 64 off
  have base := start.low
  have high := start.high
  have addr : ptr.toNat=a.caller.rsp.toNat+off := toNat_add_ofNat high (by omega)
  have bound : ptr.toNat+bits/8≤Memory.userLimit := by omega
  have savedRange : Within (ptr,bits/8) (windowRange a.caller.rsp 1120 top) := by
    unfold Within; dsimp only; rw [start.base]; omega
  have atSlot {m : KernelData} (win : Window m a.caller.rsp 1120 top) (k : Nat) (small : k≤1120) :
      Apart m ptr (bits/8) (a.caller.rsp-BitVec.ofNat 64 k) 8 := by
    have loc := win.at_ small
    apply win.injective.apart bound (by rw [loc]; omega)
    right; change (a.caller.rsp-BitVec.ofNat 64 k).toNat+8≤ptr.toNat; omega
  cases h with
  | denied _ _ no => exact (nz no).elim
  | failed _ _ _ _ _ _ _ no => exact (nz no).elim
  | @opened e m v inner mid ans H r saved child _ actual nonzero same store =>
    have spills := StackWords.save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem
    have pre : memLoad (Fopen.input a.caller) ptr bits=memLoad a.caller.mem ptr bits := by
      apply spills.load bound
      intro x hx; obtain ⟨⟨i,z⟩,_,rfl⟩ := List.mem_map.mp hx
      exact atSlot start (8*i.val) (by have := i.isLt; omega)
    have rep := reply r (r.before.current.symm.trans r.current)
    have after := start.of_space (rep.1.mspace.trans spills.space)
    have childMem : memLoad inner.mem ptr bits=memLoad m ptr bits := by
      apply child.frame.load bound
      intro x hx; rcases List.mem_cons.mp hx with rfl|rest
      · have link : word v 4-8=a.caller.rsp-BitVec.ofNat 64 48 := by rw [saved.sp]; change a.caller.rsp-40-8=a.caller.rsp-48; bv_omega
        change Apart m ptr (bits/8) (word v 4-8) 8; rw [link]; exact atSlot after 48 (by decide)
      · obtain rfl := List.mem_singleton.mp rest; exact atSlot after 48 (by decide)
    have innerWin := after.of_space child.frame.space
    have stage : memLoad (OpenEntry.callMem inner true) ptr bits=memLoad inner.mem ptr bits := by
      apply (Fdopen.prefixFrame inner).load bound
      intro x hx; obtain ⟨⟨i,z⟩,_,rfl⟩ := List.mem_map.mp hx
      change Apart inner.mem ptr (bits/8) (StackWords.slot inner i) 8
      have isp : inner.rsp=a.caller.rsp-BitVec.ofNat 64 48 := child.sp
      rw [Window.slot_eq inner isp i,BitVec.sub_sub,←BitVec.ofNat_add]
      exact atSlot innerWin (48+8*i.val) (by have := i.isLt; omega)
    obtain ⟨args,allocated,A,_,fail|done_⟩ := actual
    · exact (nonzero fail.1).elim
    have payload := coveredLoad A.heap (show FileHeap.Covered a.keep ptr (bits/8) from ⟨_,_,off,keep,rfl,fits⟩) (Nat.le_refl _)
    obtain ⟨ws,fr,ranges⟩ := openedFinishRanges child.sp empty A done_
    rw [store] at finish ⊢
    have win := finish.of_space fr.space.symm
    refine (fr.load bound ?_).trans (payload.trans (stage.trans (childMem.trans ((rep.1.load ptr bits).trans pre))))
    intro x hx
    rcases ranges x hx with part|rfl|⟨k,_,small,rfl⟩
    · have limit := (FileHeap.allocationAccess A.heap.inv done_.owned).1.1
      exact win.injective.apart bound (Nat.le_trans part.2 limit) (NumDisjoint.within savedRange part
        (alloc_foreign A.heap.inv done_.owned geo.stackForeign).symm)
    · have stack := geo.stackBase
      apply win.injective.apart bound (by decide)
      right; change 0x4177c0+8≤ptr.toNat; omega
    · exact atSlot win k (by omega)

end ProvableZdr.Llama2c.ReadCheckpoint
