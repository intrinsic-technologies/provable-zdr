import ProvableZdr.Mallocng.AllocSlot.RecycleQueueRun
import ProvableZdr.Mallocng.AllocSlot.Stack
import ProvableZdr.Mallocng.AllocSlot.Epilogue

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (AllInjective KeptBytes NumDisjoint Range)
open ProvableZdr.Llama2c.StackWords

def recycleWrites (H : HeapState) (a : BitVec 64) : List Range :=
  [(a+32,8),(a,16),(a+16,16)]++recycleQueueWrites H a

/-- Only the issued meta, the two ends of the pre-existing free ring, and
the free head within the context can be written on either failure path. -/
theorem recycleWrites_scope {E H a} (wf : HeapWF E H) (issued : H.Issued a) {w : Range} (hw : w∈recycleWrites H a) :
    w=(ctxAddr+16,8) ∨ ∃ r∈H.regions, r.kind=.metaArea ∧ Within w r.range := by
  let sl : AreaSlot H a := by obtain ⟨A,ha,k,hk,e,_⟩ := issued; exact ⟨A,ha,k,hk,e⟩
  have within {x : BitVec 64} (sx : AreaSlot H x) (off n : Nat) (h : off+n≤40) :
      ∃ r∈H.regions,r.kind=.metaArea ∧ Within (x+BitVec.ofNat 64 off,n) r.range := by
    obtain ⟨r,hr,kind,win,_⟩ := wf.layout.slot_region sx
    exact ⟨r,hr,kind,(struct_sub (Nat.le_trans win.2 (wf.regionsLow r hr)) h).trans win⟩
  rcases List.mem_append.mp hw with clear|queue
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at clear
    rcases clear with rfl|rfl|rfl
    · exact .inr (within sl 32 8 (by decide))
    · exact .inr (by simpa using within sl 0 16 (by decide))
    · exact .inr (within sl 16 16 (by decide))
  · cases e : H.frees with
    | nil =>
      simp only [recycleQueueWrites,e,List.mem_cons,List.not_mem_nil,or_false] at queue
      rcases queue with rfl|rfl
      · exact .inr (by simpa using within sl 0 16 (by decide))
      · exact .inl rfl
    | cons f fs =>
      obtain ⟨head,tail⟩ := freeEnds_mem e
      simp only [recycleQueueWrites,e,List.mem_cons,List.not_mem_nil,or_false] at queue
      rcases queue with rfl|rfl|rfl|rfl
      · exact .inr (within sl 8 8 (by decide))
      · exact .inr (by simpa using within sl 0 8 (by decide))
      · exact .inr (within (wf.layout.areaSlot_of_issued (List.mem_append_right _ tail)) 8 8 (by decide))
      · exact .inr (by simpa using within (wf.layout.areaSlot_of_issued (List.mem_append_right _ head)) 0 8 (by decide))

theorem recycle_kept (m : KernelData) (H : HeapState) (a : BitVec 64) :
    KeptBytes m (recycleQueue (clearUnused m a) H a) (recycleWrites H a) :=
  (clearUnused_kept m a).trans (recycleQueue_kept _ H a)

theorem recycle_saved {E H m a c} (wf : HeapWF E H) (issued : H.Issued a) (stack : SlotStack c H)
    (saved : SavedWords c m) (inj : AllInjective m) :
    SavedWords c (recycleQueue (clearUnused m a) H a) := by
  apply saved.kept (recycle_kept m H a)
  intro i w hw
  rcases recycleWrites_scope wf issued hw with rfl|⟨r,hr,_,win⟩
  · exact inj.apart (saved.rd i).1 (by decide) (stack.ctxInterior (by unfold Within; decide) (by decide) i).symm
  · exact inj.apart (saved.rd i).1 (Nat.le_trans win.2 (wf.regionsLow r hr))
      (NumDisjoint.within win ⟨Nat.le_refl _,Nat.le_refl _⟩ (stack.regions r hr i)).symm

/-- None of these stores touches the user's live bytes, including when the
failed allocation immediately follows issuance of a new meta area. -/
theorem recycle_users {E H m a} (inv : HeapInv E m H) (issued : H.Issued a) (inj : AllInjective m) :
    BytesKept m (recycleQueue (clearUnused m a) H a) H.allocs := by
  intro buf hb i hi
  obtain ⟨t,ht,⟨o,kind⟩,l,h⟩ := inv.1.allocsGroup buf hb
  have win : Within buf t.range := ⟨l,h⟩
  have low := Nat.le_trans win.2 (inv.1.regionsLow t ht)
  have pos : (buf.1+BitVec.ofNat 64 i).toNat=buf.1.toNat+i :=
    toNat_add_small (by unfold Memory.userLimit at low;omega)
  apply (recycle_kept m H a).2 _ (by omega)
  intro w hw
  have bw : Within (buf.1+BitVec.ofNat 64 i,1) buf := ⟨by dsimp only;rw [pos];omega,by dsimp only;rw [pos];omega⟩
  rcases recycleWrites_scope inv.1 issued hw with rfl|⟨r,hr,area,sub⟩
  · exact inj.apart (by omega) (by decide) (NumDisjoint.within (bw.trans win) (by unfold Within; decide) (inv.1.regionsCtx t ht))
  · have diff : t≠r := by intro eq; rw [eq,area] at kind;contradiction
    exact inj.apart (by omega) (Nat.le_trans sub.2 (inv.1.regionsLow r hr))
      (NumDisjoint.within (bw.trans win) sub (inv.1.layout.regions_disjoint ht hr diff))

end ProvableZdr.Mallocng.AllocSlot
