import ProvableZdr.Llama2c.Musl.Stdio.FcloseKernel

namespace ProvableZdr.Llama2c.Musl.Stdio.Fclose
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure Repaired (c : Call) (m : KernelData) (p n hd : Ptr) : Prop where
  head : memLoad m ListAdd.head 64=(if hd=fp c then n else hd)
  previous : p≠0 → field m p 112 64=n
  next : n≠0 → field m n 104 64=p

theorem repaired {c m p n hd} (room : LinkRoom c m p n hd)
    (neighbors : p≠0 → n≠0 → Apart m (p+112) 8 (n+104) 8) : Repaired c (unlinked c m p n hd) p n hd := by
  let a := neighbor m p 112 n
  let k := neighbor a n 104 p
  have fr := neighborFrame m p 112 n
  have both := fr.trans (neighborFrame a n 104 p)
  have mem : memLoad k ListAdd.head 64=hd := (both.load room.list.1.1 (fun w hw => (room.apart w hw).1)).trans room.list.2.2
  have pHd (ne : p≠0) : Apart m (p+112) 8 ListAdd.head 8 :=
    (room.apart (p+112,8) (List.mem_append_left _ (by rw [neighborRange,ite_eq_right ne]; exact List.mem_singleton_self _))).1.symm
  have nHd (ne : n≠0) : Apart m (n+104) 8 ListAdd.head 8 :=
    (room.apart (n+104,8) (List.mem_append_right _ (by rw [neighborRange,ite_eq_right ne]; exact List.mem_singleton_self _))).1.symm
  have one (ne : p≠0) : memLoad a (p+112) 64=n := by
    unfold a neighbor; rw [ite_eq_right ne]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ (room.pWrite ne)
  have pval (ne : p≠0) : memLoad k (p+112) 64=n := by
    apply ((neighborFrame a n 104 p).load (room.pWrite ne).1 ?_).trans (one ne)
    intro w hw; by_cases nz : n=0
    · simp [neighborRange,nz] at hw
    · obtain rfl : w=(n+104,8) := by rw [neighborRange,ite_eq_right nz] at hw; exact List.mem_singleton.mp hw
      exact Apart.of_space' fr.space (neighbors ne nz)
  have nval (ne : n≠0) : memLoad k (n+104) 64=p := by
    unfold k neighbor; rw [ite_eq_right ne]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ (fr.writable (room.nWrite ne))
  by_cases head : hd=fp c
  · unfold unlinked; dsimp only; rw [ite_eq_left head]; refine ⟨?_,?_,?_⟩
    · rw [ite_eq_left head]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ (both.writable room.list.2.1)
    · intro ne; exact (memLoad_memStore_apart_kernel k _ (room.pWrite ne).1 (Apart.of_space' both.space (pHd ne))).trans (pval ne)
    · intro ne; exact (memLoad_memStore_apart_kernel k _ (room.nWrite ne).1 (Apart.of_space' both.space (nHd ne))).trans (nval ne)
  · unfold unlinked; dsimp only; rw [ite_eq_right head]; exact ⟨by rw [ite_eq_right head]; exact mem,pval,nval⟩

/-- Geometry at the list updates and the FILE's actual deallocation. Live
neighbors retain both linkage bytes and allocation ownership across free. -/
structure KeepList (c : Call) (m : KernelData) (p n hd : Ptr) (a : Mallocng.HeapCall) : Prop where
  neighbors : p≠0 → n≠0 → Apart (locked c m) (p+112) 8 (n+104) 8
  headStack : Apart (removed c m p n hd) ListAdd.head 8 (childSlot c) 8
  prevStack : p≠0 → Apart (removed c m p n hd) (p+112) 8 (childSlot c) 8
  nextStack : n≠0 → Apart (removed c m p n hd) (n+104) 8 (childSlot c) 8
  headKept : (ListAdd.head,8)∈a.keep
  prevLive : p≠0 → (p,allocationBytes)∈a.H.allocs ∧ p≠fp c
  nextLive : n≠0 → (n,allocationBytes)∈a.H.allocs ∧ n≠fp c

theorem repairedAfterFree {c m p n hd v a o H'} (h : KeepList c m p n hd a) (links : LinkRoom c (locked c m) p n hd)
    (args : HookArgs .file c (dropped c m p n hd) v a.call) (heap : Mallocng.HeapPost a o H' Mallocng.freeScratch none)
    (kept : Mallocng.BytesKept a.call.mem o.store H'.allocs)
    (owns : ∀ x size, FileHeap.owns H' o.store x size ↔ FileHeap.owns a.H a.call.mem x size ∧ x≠fp c) :
    Repaired c o.store p n hd := by
  have list := repaired links h.neighbors
  let k := removed c m p n hd
  have fr : KeptBytes k a.call.mem [(childSlot c,8),(childSlot c,8),(childSlot c,8)] := by
    rw [args.store]; exact ((KeptBytes.store k _ Hook.unlock.pc).trans (KeptBytes.store _ _ Hook.getln.pc)).trans (KeptBytes.store _ _ Hook.file.pc)
  have wordAt (ptr : Ptr) (low : ptr.toNat+8≤Memory.userLimit) (apart : Apart k ptr 8 (childSlot c) 8) :
      memLoad a.call.mem ptr 64=memLoad k ptr 64 := by
    apply fr.load low; intro w hw; simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hw; subst w; exact apart
  refine ⟨?_,?_,?_⟩
  · have head := FileHeap.fieldKept (off:=0) (bits:=64) heap.keep h.headKept (by decide)
    have eq : memLoad o.store ListAdd.head 64=memLoad a.call.mem ListAdd.head 64 := by simpa [field] using head
    exact eq.trans ((wordAt _ links.list.1.1 h.headStack).trans list.head)
  · intro ne
    have own := (owns p allocationBytes).mpr (h.prevLive ne)
    exact (FileHeap.fieldKept (off:=112) (bits:=64) kept own (by decide)).trans
      ((wordAt _ (links.pWrite ne).1 (h.prevStack ne)).trans (list.previous ne))
  · intro ne
    have own := (owns n allocationBytes).mpr (h.nextLive ne)
    exact (FileHeap.fieldKept (off:=104) (bits:=64) kept own (by decide)).trans
      ((wordAt _ (links.nWrite ne).1 (h.nextStack ne)).trans (list.next ne))

end ProvableZdr.Llama2c.Musl.Stdio.Fclose
