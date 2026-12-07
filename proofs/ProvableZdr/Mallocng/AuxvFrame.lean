import ProvableZdr.Mallocng.Contracts

namespace ProvableZdr.Mallocng
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Range NumDisjoint KeptBytes AllInjective)

/-- Transport a single auxv witness when each protected readable range remains
readable and every 64-bit word inside it retains its value. -/
theorem AuxvOutside.transfer {ws m z} (h : AuxvOutside ws m)
    (read : ∀ {p n}, Readable m p n → (∀ w ∈ ws, NumDisjoint (p,n) w) → Readable z p n)
    (load : ∀ {p n a}, Readable m p n → (∀ w ∈ ws, NumDisjoint (p,n) w) →
      Within (a,8) (p,n) → memLoad z a 64 = memLoad m a 64) : AuxvOutside ws z := by
  obtain ⟨rd,aux,bound,view,random,apart⟩ := h
  let p := memLoad m libcAuxvAddr 64
  have cell := fun w hw => (apart w hw).1
  have vec := fun w hw => (apart w hw).2.1
  have pointer := load rd cell ⟨Nat.le_refl _,Nat.le_refl _⟩
  refine ⟨read rd cell,aux,bound,?_,fun e he tag => read (random e he tag) (fun w hw => (apart w hw).2.2 e he tag),?_⟩
  · rw [pointer]
    obtain ⟨rv,items,last⟩ := view
    have wordAt (k : Nat) (hi : k+8 ≤ 16*aux.length+8) :
        memLoad z (p+BitVec.ofNat 64 k) 64 = memLoad m (p+BitVec.ofNat 64 k) 64 := by
      have addr := toNat_add_ofNat rv.1 (show k < 16*aux.length+8 by omega)
      apply load rv vec
      change p.toNat ≤ (p+BitVec.ofNat 64 k).toNat ∧ (p+BitVec.ofNat 64 k).toNat+8 ≤ p.toNat+(16*aux.length+8)
      change (p + BitVec.ofNat 64 k).toNat = p.toNat+k at addr
      rw [addr]; omega
    refine ⟨read rv vec,?_,(wordAt (16*aux.length) (Nat.le_refl _)).trans last⟩
    intro i hi
    obtain ⟨nz,key,val,keyRead,valRead⟩ := items i hi
    exact ⟨nz,key,val,(wordAt (16*i) (by omega)).trans keyRead,(wordAt (16*i+8) (by omega)).trans valRead⟩
  · rw [pointer]; exact apart

theorem AuxvOutside.kept {ws m z W} (h : AuxvOutside ws m) (kb : KeptBytes m z W)
    (inj : AllInjective m) (low : ∀ u ∈ W, u.1.toNat+u.2 ≤ Memory.userLimit)
    (sites : ∀ u ∈ W, ∃ w ∈ ws, Within u w) : AuxvOutside ws z := by
  apply h.transfer (fun rd _ => kb.readable rd)
  intro p n a rd sep sub
  apply kb.load_disj inj (Nat.le_trans sub.2 rd.1)
  intro u hu
  obtain ⟨w,hw,inside⟩ := sites u hu
  exact ⟨low u hu,NumDisjoint.within sub inside (sep w hw)⟩

/-- A zero-init return keeps the original vector readable and apart from the returned heap. -/
theorem HeapPost.auxv {c o J depth req} (post : HeapPost c o J depth req)
    (pre : HeapPre c c.call.args c.call.mem depth req) (zero : J.ctx.initDone = 0) :
    AuxvOk {c with H := J} o.store depth := by
  obtain ⟨initial,subset⟩ := post.cold zero
  let stack : Range := (scratchBase c depth,depth+8)
  let ws := auxvRanges stack c.tp c.H
  have entry : AuxvOutside ws c.call.mem := pre.auxv initial
  have outside {p n} (sep : ∀ w ∈ ws, NumDisjoint (p,n) w) {x : Nat}
      (lo : p.toNat ≤ x) (hi : x < p.toNat+n) :
      OffHeap c.H J x ∧ OutsideAll (ownWrites c depth) x := by
    have miss (w : Range) (hw : w ∈ ws) : ¬(w.1.toNat ≤ x ∧ x < w.1.toNat + w.2) := by
      have d := sep w hw
      unfold NumDisjoint at d
      dsimp only at d
      omega
    constructor
    · intro r hr
      have old : r ∈ c.H.regions := (List.mem_append.mp hr).elim id (subset r)
      exact miss r.range (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem old))))
    · intro u hu
      simp only [ownWrites,scratch,List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl | rfl | rfl
      · exact miss _ (by simp [ws,auxvRanges])
      · exact miss _ (by simp [ws,auxvRanges])
      · have full := miss stack (by simp [ws,auxvRanges])
        dsimp only [stack] at full ⊢
        omega
  have kept : AuxvOutside ws o.store := by
    apply entry.transfer
    · intro p n rd sep
      refine ⟨rd.1,fun i hi => ?_⟩
      rw [post.frame.mappings _ (outside sep (Nat.le_add_right _ _) (Nat.add_lt_add_left hi _)).1]
      exact rd.2 i hi
    · intro p n a rd sep sub
      apply memLoad_congr
      intro i hi
      change i < 8 at hi
      have address : (a+BitVec.ofNat 64 i).toNat=a.toNat+i := toNat_add_ofNat (show a.toNat+8≤Memory.userLimit from Nat.le_trans sub.2 rd.1) hi
      have cover := outside sep (x := (a+BitVec.ofNat 64 i).toNat)
        (by rw [address]; have := sub.1; change p.toNat ≤ a.toNat at this; omega)
        (by rw [address]; have := sub.2; change a.toNat+8 ≤ p.toNat+n at this; omega)
      apply post.frame.bytes _ _ cover.1 cover.2
      rw [address]; have := sub.2; change a.toNat+8 ≤ p.toNat+n at this; have := rd.1; omega
  apply kept.sub
  intro u hu
  have member : u ∈ ws := by
    simp only [auxvRanges,List.mem_cons,List.mem_map] at hu
    rcases hu with rfl | rfl | rfl | ⟨r,hr,rfl⟩
    · exact List.mem_cons_self
    · simp [ws,auxvRanges]
    · simp [ws,auxvRanges]
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (subset _ hr))))
  exact ⟨u,member,Nat.le_refl _,Nat.le_refl _⟩

end ProvableZdr.Mallocng
