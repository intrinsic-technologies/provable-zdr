import ProvableZdr.Mallocng.Public.ReuseChoice

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word KeptBytes)
open AllocSlot hiding blk

private theorem conditional_head {H m sc} (cls : sc<48) (g : Meta) :
    HeapStores H m (if g.freed=allMask32 g then memStore m (activeAddr sc) g.addr else m) := by
  split
  · exact head_store H m cls _
  · exact .refl _ _

private theorem rotation_pages {sc H m k Y z} (walk : HeadRotations sc H m k Y z) :
    Y.dataPages = H.dataPages := by
  induction walk with
  | done => rfl
  | step _ _ ih => exact ih

private theorem ring_taken {E H m sc n o limit} (wf : HeapWF E H) (chosen : ChosenClass n sc)
    (small : n<mmapThreshold) (out : RingTake E H m sc limit o) : Taken E H m sc n o := by
  obtain ⟨_,_,Y,z,g,rotation,member,cls,empty,head,store,inv,mask,idx,last,vac⟩ := out
  obtain ⟨metas,slots,regions,base,k⟩ := rotation_stores (chosen.fits small).1 rotation
  have take := activated_taken (g:=g) wf member chosen small (rotation_pages rotation) (by simp [Budget.vacancies,metas]) (RingState.rotate rotation) empty regions slots base (metas ▸ member) head cls rfl rfl rfl
    (show ActivatedTake E Y g z o from ⟨store,inv,mask,idx,last,fun t ht => vac t (slots ▸ ht)⟩)
  exact take.prepend rfl rfl rfl rfl rfl (.refl _ _) k

private theorem expanded_taken {E H m sc n g o} (wf : HeapWF E H) (hg : g∈H.metas)
    (chosen : ChosenClass n sc) (small : n<mmapThreshold) (hc : g.sc=sc) (head : H.active sc=g.addr) (empty : g.avail=0) (b : BitVec 8)
    (out : ActivatedTake E (activeState H g b) {g with activeByte:=b} (memStore m (g.group+8) b) o) :
    Taken E H m sc n o := by
  let y := {g with activeByte:=b}
  have member : y∈(activeState H g b).metas := by
    have h := mem_updMetas (Φ:=withActiveAt g.addr b) hg
    simpa [y,activeState,withActiveAt] using h
  exact (activated_taken (Y:=activeState H g b) (g:=y) wf hg chosen small rfl (Budget.expanded_vacancies H g b) (RingState.expand _ _ _ _) empty rfl rfl rfl member head hc rfl rfl rfl out).prepend
    rfl rfl rfl rfl rfl (.refl _ _) (index_store wf hg m b)

private theorem singleton_taken {E H d sc n g o} (wf : HeapWF E H) (hg : g∈H.metas)
    (chosen : ChosenClass n sc) (small : n<mmapThreshold) (hc : g.sc=sc) (ring : H.rings sc=[g.addr]) (empty : g.avail=0)
    {J i} (inv : HeapInv E o.store J) (mask : word o.values 0=BitVec.ofNat 64 i)
    (bound : i≤g.lastIdx) (vac : ∀ t∈H.slots,t.owner=g.addr → t.idx≠i)
    (out : SingletonResult d H g o.store J i) : Taken E H (saved d) sc n o := by
  have cls := (chosen.fits small).1
  have head : H.active sc=g.addr := by simp [HeapState.active,ring]
  rcases out with ⟨store,rfl,rfl⟩|⟨store,rfl,rfl⟩|⟨j,_,store,rfl,rfl⟩
  · have nz : g.avail≠0 := by
      intro zero; rw [zero,show (0:BitVec 32).ctz.toNat=32 by decide +kernel] at bound
      exact (Nat.not_lt.mpr bound) (Nat.mod_lt _ (by decide))
    exact available_taken wf hg hc chosen small head nz mask store inv
  · let z := memStore (saved d) (activeAddr g.sc) g.addr
    let z' := if g.freed=allMask32 g then memStore z (activeAddr g.sc) g.addr else z
    have take : ActivatedTake E H g z' o := ⟨store,inv,mask,
      by
        have high : g.lastIdx<32 := Nat.mod_lt _ (by decide)
        have pos : g.freed &&& actMask g≠0 := by
          intro zero; rw [zero,show (0:BitVec 32).ctz.toNat=32 by decide +kernel] at bound; omega
        have hit := BitVec.getLsbD_true_ctz_of_ne_zero pos
        simp only [BitVec.getLsbD_and,Bool.and_eq_true] at hit
        simpa only [actMask_getLsbD,decide_eq_true_eq] using hit.2,
      bound,vac⟩
    exact (activated_taken wf hg chosen small rfl rfl (.refl _ _) empty rfl rfl rfl hg head hc rfl rfl rfl take).prepend rfl rfl rfl rfl rfl (.refl _ _)
      ((head_store H (saved d) (hc ▸ cls) _).trans (conditional_head (hc ▸ cls) g))
  · let b := expandedByte g (g.activeIdx+2+j)
    let y := {g with activeByte:=b}
    have take : ActivatedTake E (activeState H g b) y (memStore (memStore (saved d) (activeAddr g.sc) g.addr) (g.group+8) b) o := by
      refine ⟨store,inv,mask,?_,bound,vac⟩
      have nz : y.freed &&& actMask y ≠ 0 := by
        intro zero
        change (y.freed &&& actMask y).ctz.toNat≤y.lastIdx at bound
        rw [zero,show (0:BitVec 32).ctz.toNat=32 by decide +kernel] at bound
        exact (Nat.not_lt.mpr bound) (Nat.mod_lt _ (by decide))
      have hit := BitVec.getLsbD_true_ctz_of_ne_zero nz
      simp only [BitVec.getLsbD_and,Bool.and_eq_true] at hit
      simpa only [actMask_getLsbD,decide_eq_true_eq] using hit.2
    exact (expanded_taken wf hg chosen small hc head empty b take).prepend rfl rfl rfl rfl rfl (.refl _ _) (head_store H (saved d) (hc ▸ cls) _)

theorem taken_of_reused {c sc d o n} (wf : HeapWF c.E c.H) (chosen : ChosenClass n sc)
    (small : n<mmapThreshold) (used : Reused c sc d o) : Taken c.E c.H (saved d) sc n o := by
  cases used with
  | available hg hc head nz mask store inv =>
    exact available_taken wf hg hc chosen small head nz mask store inv
  | singleton hg hc head room inv mask bound vac out =>
    exact singleton_taken wf hg chosen small hc head room inv mask bound vac out
  | multi _ _ _ _ _ out => exact ring_taken wf chosen small out
  | @exhausted g a rest hg hc head noavail nofreed out =>
    subst sc
    let Y := dequeueState c.H g
    let z := dequeuedStore (saved d) g
    have after := dequeue_wf wf hg head noavail nofreed
    have stores : HeapStores c.H (saved d) z :=
      ⟨_,dequeue_kept _ _,fun _ h => ⟨dequeue_footprint_wf wf hg (head ▸ List.mem_cons_self) h,
        ring_dequeue_writes wf hg (head ▸ List.mem_cons_self) h⟩⟩
    refine Taken.prepend (H:=c.H) (m:=saved d) (J:=Y) (z:=z) ?_ rfl (Budget.dequeue_vacancies _ _) rfl rfl rfl (RingState.dequeue _ _) stores
    rcases out with h|⟨x,hx,ring,cls,empty,act|⟨j,_,exp⟩⟩
    · exact ring_taken after chosen small h
    · have active : Y.active g.sc=x.addr := by simp [Y,HeapState.active,ring]
      exact (activated_taken after hx chosen small rfl rfl (.refl _ _) empty rfl rfl rfl hx active cls rfl rfl rfl act).prepend
        rfl rfl rfl rfl rfl (.refl _ _) (conditional_head (chosen.fits small).1 x)
    · have active : Y.active g.sc=x.addr := by simp [Y,HeapState.active,ring]
      exact expanded_taken after hx chosen small cls active empty _ exp

theorem reuse_frame : ReuseFrame := by
  intro c sc d o hp input ret df used
  have taken := taken_of_reused hp.inv.1 input.chosen input.small used
  obtain ⟨J,inv,pages,credit,regions,users,base,_,_,⟨V,changes,where_⟩,choice⟩ := taken
  obtain ⟨W,start,stack⟩ := slot_prefix input
  have mem := slot_memory hp inv regions users base (start.trans changes) (by
    intro w hw; exact (List.mem_append.mp hw).elim (fun h => .inl (stack w h)) (fun h => .inr (where_ w h).1))
  have caller := pure_slot_caller hp input regions changes (fun w hw => .inr (where_ w hw).1)
  obtain ⟨v,regs,_,_,_,_,dir,_⟩ := input.source
  obtain ⟨g,i,hg,rest⟩ := choice
  exact ⟨_,slot19_of_return hp input ret ((congrArg (Value.get 1) (df.trans (dir.trans regs.df))).trans hp.df) mem caller (.reused pages credit inv.1 hg) (.inr ⟨g,i,hg,rest⟩)⟩

end ProvableZdr.Mallocng.Malloc.Public
