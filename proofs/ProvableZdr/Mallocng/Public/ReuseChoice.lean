import ProvableZdr.Mallocng.Public.ReuseStore

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word)
open AllocSlot hiding blk

/-- Heap and memory facts shared by every reusable-ring result. -/
def Taken (E : HeapEnv) (H : HeapState) (m : KernelData) (sc n : Nat) (o : Output) : Prop :=
  ∃ J, HeapInv E o.store J ∧ J.dataPages=H.dataPages ∧
    Budget.vacancies H ≤ Budget.vacancies J + 1 ∧ J.regions=H.regions ∧ J.allocs=H.allocs ∧ J.dataBase=H.dataBase ∧
    RingState sc H J ∧ (1<sc → Budget.vacancies J = Budget.vacancies H) ∧ HeapStores H m o.store ∧ ChosenSlot J sc n o.values

theorem Taken.prepend {E J H m z sc n o} (taken : Taken E J z sc n o)
    (pages : J.dataPages=H.dataPages) (credit : Budget.vacancies J=Budget.vacancies H)
    (r : J.regions=H.regions) (a : J.allocs=H.allocs) (b : J.dataBase=H.dataBase) (ring : RingState sc H J) (h : HeapStores H m z) :
    Taken E H m sc n o := by
  obtain ⟨out,inv,pg,loss,r',a',b',rings,large,writes,choice⟩ := taken
  exact ⟨out,inv,pg.trans pages,credit ▸ loss,r'.trans r,a'.trans a,b'.trans b,ring.trans rings,fun big => (large big).trans credit,
    h.trans (writes.transfer r.symm a.symm ring.metas.symm),choice⟩

private theorem clear_selected {x : BitVec 32} (nz : x≠0) :
    (x-BitVec.twoPow 32 x.ctz.toNat).getLsbD x.ctz.toNat=false := by
  rw [clearLow_eq x nz]; simp [BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_twoPow]

private theorem mask_nonzero {x : BitVec 32} {g : Meta} (h : x.ctz.toNat≤g.lastIdx) : x≠0 := by
  rintro rfl
  have high : g.lastIdx<32 := Nat.mod_lt _ (by decide)
  rw [show (0:BitVec 32).ctz.toNat=32 by decide +kernel] at h; omega

theorem available_taken {E H m sc n o g} (wf : HeapWF E H) (hg : g∈H.metas) (hc : g.sc=sc)
    (chosen : ChosenClass n sc) (small : n<mmapThreshold) (head : H.active sc=g.addr) (nz : g.avail≠0)
    (mask : word o.values 0=BitVec.ofNat 64 g.avail.ctz.toNat) (store : o.store=memStore m (g.addr+24) (remainingAvail g))
    (inv : HeapInv E o.store (H.updMetas (setAvail g.addr (remainingAvail g)))) : Taken E H m sc n o := by
  let new := {g with avail:=remainingAvail g}
  have member := mem_updMetas (Φ:=setAvail g.addr (remainingAvail g)) hg
  have inside : new∈(H.updMetas (setAvail g.addr (remainingAvail g))).metas := by simpa [setAvail,new] using member
  obtain ⟨_,bound,free,vac⟩ := available_index wf hg nz
  have fit := (reused_layout wf hg (hc ▸ chosen) small (.inl nz)).2
  have cls : new.sc<48 := hc ▸ (chosen.fits small).1
  have shape := layout_of_bounds (inv.1.classBounds new inside cls) (hc ▸ chosen) small
  refine ⟨_,inv,rfl,Budget.selected_vacancies wf hg nz,rfl,rfl,rfl,RingState.update _ _ _ (setAvail_shape _ _),
    fun big => Budget.parentSelection_vacancies wf hg (hc ▸ big) _,?_,new,_,inside,head,hc,mask,bound,clear_selected nz,free,
    fun t ht owner eq => vac t ht owner.symm eq.symm,shape,fit⟩
  rw [store]; exact ⟨_,ProvableZdr.Llama2c.KeptBytes.store _ _ _,fun w hw => List.mem_singleton.mp hw ▸ ⟨.inr (availableWrite wf hg),ring_mask_write wf hg (k:=24) (by decide)⟩⟩

/-- Activate and take a bit, including a group whose active byte was expanded.
The packed word alone determines class, stride, and last index. -/
theorem activated_taken {E H Y m sc n o} {orig g : Meta} (wf : HeapWF E H) (hg : orig∈H.metas)
    (chosen : ChosenClass n sc) (small : n<mmapThreshold)
    (pages : Y.dataPages=H.dataPages) (credit : Budget.vacancies Y=Budget.vacancies H)
    (ring : RingState sc H Y) (noAvail : g.avail=0) (r : Y.regions=H.regions) (slots : Y.slots=H.slots) (base : Y.dataBase=H.dataBase)
    (member : g∈Y.metas) (head : Y.active sc=g.addr) (hc : g.sc=sc)
    (addr : g.addr=orig.addr) (shape : g.word=orig.word) (freed : g.freed=orig.freed)
    (out : ActivatedTake E Y g m o) : Taken E H m sc n o := by
  obtain ⟨store,inv,mask,_,idx,vac⟩ := out
  let bits := g.freed &&& actMask g
  have nz : bits≠0 := mask_nonzero idx
  have hit := BitVec.getLsbD_true_ctz_of_ne_zero nz
  have nonzero : orig.freed≠0 := by intro zero; apply nz; simp [bits,freed,zero]
  have origClass : orig.sc=sc := by simpa only [Meta.sc,shape] using hc
  have cap := (reused_layout wf hg (origClass ▸ chosen) small (.inr nonzero)).2
  let new := {g with avail:=bits-BitVec.twoPow 32 bits.ctz.toNat,freed:=g.freed &&& ~~~actMask g}
  have inside : new∈(activatedHeap Y g).metas := by
    have a := mem_updMetas (Φ:=activateMeta g.addr) member
    have b := mem_updMetas (Φ:=setAvail g.addr (remainingAvail (activateMeta g.addr g))) a
    simpa [new,bits,activateMeta,setAvail,remainingAvail,activatedHeap] using b
  have cls : g.sc<48 := hc ▸ (chosen.fits small).1
  have layout := layout_of_bounds (inv.1.classBounds new inside cls) (hc ▸ chosen) small
  have capacity : n+4≤new.stride := by simpa [new,Meta.stride,Meta.lastIdx,Meta.maplen,Meta.sc,shape] using cap
  have clear : new.freed.getLsbD bits.ctz.toNat=false := by
    change (g.freed &&& ~~~actMask g).getLsbD bits.ctz.toNat=false
    change (g.freed &&& actMask g).getLsbD bits.ctz.toNat=true at hit
    simp only [BitVec.getLsbD_and,Bool.and_eq_true] at hit
    simp [BitVec.getLsbD_and,BitVec.getLsbD_not,hit.2]
  refine ⟨_,inv,pages,credit ▸ Budget.activated_loss inv.1 member noAvail nz,r,by change Y.allocs=H.allocs; simp [HeapState.allocs,slots],base,ring.trans (RingState.activate _ _ _),
    fun big => (parent_activated_vacancies inv.1 member (hc ▸ big)).trans credit,?_,new,bits.ctz.toNat,inside,
    head,hc,mask,idx,clear_selected nz,clear,fun t ht owner eq => vac t ht owner.symm eq.symm,layout,capacity⟩
  rw [store]; exact activated_stores wf hg m g addr cls

end ProvableZdr.Mallocng.Malloc.Public
