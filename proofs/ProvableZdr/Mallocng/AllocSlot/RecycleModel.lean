import ProvableZdr.Mallocng.AllocSlot.RecycleClear
import ProvableZdr.Mallocng.NtfRun
import ProvableZdr.Mallocng.AllocMeta.Slots

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (AllInjective KeptBytes NumDisjoint Range)

/-- The two inlined queue updates. The comparison is on the free-meta ring,
independent of the active size-class ring. -/
noncomputable def recycleQueue (m : KernelData) (H : HeapState) (a : BitVec 64) : KernelData :=
  match H.frees with
  | [] => memStore (memStore m a (pairOf a)) (ctxAddr+16) a
  | f::_ =>
    let tail := H.freeAddrs.getLastD 0
    memStore (memStore (memStore (memStore m (a+8) f.addr) a tail) (tail+8) a) f.addr a

def recycleQueueWrites (H : HeapState) (a : BitVec 64) : List Range :=
  match H.frees with
  | [] => [(a,16),(ctxAddr+16,8)]
  | f::_ => [(a+8,8),(a,8),(H.freeAddrs.getLastD 0+8,8),(f.addr,8)]

theorem recycleQueue_kept (m : KernelData) (H : HeapState) (a : BitVec 64) :
    KeptBytes m (recycleQueue m H a) (recycleQueueWrites H a) := by
  cases e : H.frees with
  | nil =>
    simp only [recycleQueue,recycleQueueWrites,e]
    exact (KeptBytes.store m a (pairOf a)).trans (KeptBytes.store _ _ _)
  | cons f fs =>
    simp only [recycleQueue,recycleQueueWrites,e]
    exact (((KeptBytes.store m (a+8) f.addr).trans (KeptBytes.store _ a (H.freeAddrs.getLastD 0))).trans
      (KeptBytes.store _ (H.freeAddrs.getLastD 0+8) a)).trans (KeptBytes.store _ f.addr a)

/-- The unconsumed meta belongs to a meta area disjoint from every live user
buffer's group. This supplies both new free-link exclusions. -/
theorem unused_allocsApart {E H a} (wf : HeapWF E H) (issued : H.Issued a) :
    ∀ buf∈H.allocs,NumDisjoint buf (a,40) := by
  obtain ⟨A,hA,k,hk,e,_⟩ := issued
  obtain ⟨r,hr,area,within,_⟩ := wf.layout.slot_region (show AreaSlot H a from ⟨A,hA,k,hk,e⟩)
  intro buf hb
  obtain ⟨t,ht,⟨owner,kind⟩,l,h⟩ := wf.allocsGroup buf hb
  have diff : t≠r := by intro eq; rw [eq,area] at kind; contradiction
  exact NumDisjoint.within ⟨l,h⟩ within (wf.layout.regions_disjoint ht hr diff)

/-- Queueing an issued meta after failure restores all heap invariants and
does not change the page charge. -/
theorem recycleQueue_inv {E H m a} (inv : HeapInv E m H) (inj : AllInjective m) (issued : H.Issued a)
    (fresh : a∉H.metaAddrs++H.freeAddrs) : HeapInv E (recycleQueue m H a) (freeQueue H a) := by
  have kept := recycleQueue_kept m H a
  have lo := inv.1.layout.unused_low issued fresh
  have left : Within (a,8) (a,40) := ⟨Nat.le_refl _,by dsimp; omega⟩
  have right := struct_sub lo (o:=8) (n:=8) (by decide)
  have wf := inv.1.freeQueue issued fresh (fun buf hb =>
    ⟨NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ left (unused_allocsApart inv.1 issued buf hb),
      NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ right (unused_allocsApart inv.1 issued buf hb)⟩)
  have newData := inv.2.2.of_kept kept
  refine ⟨wf,?_,?_⟩
  · cases e : H.frees with
    | nil => simpa only [recycleQueue,e] using HeapMem.freeQueueEmpty inv.1.layout inv.2.1 inj issued fresh e
    | cons f fs => simpa only [recycleQueue,e] using HeapMem.freeQueueCons inv.1.layout inv.2.1 inj issued fresh e
  · rw [freeQueue_eq]; exact newData.congr rfl rfl rfl rfl

end ProvableZdr.Mallocng.AllocSlot
