import ProvableZdr.Llama2c.Musl.Fn.CycleSpec

namespace ProvableZdr.Llama2c.Cycle
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- The source of element k in the rotation used by smoothsort. -/
def nextIndex (c : CycleCtx) (k : Nat) := if k+1 < c.n then k+1 else 0

def recordByte (c : CycleCtx) (m : KernelData) (k j : Nat) := memByte m (c.ptrs k+BitVec.ofNat 64 j)

def Records (c : CycleCtx) (m : KernelData) (i : Nat) : Prop :=
  ∀ k < c.n, ∀ j < c.width, recordByte c m k j =
    recordByte c c.call.mem (if k < i then nextIndex c k else k) j

def SavedFirst (c : CycleCtx) (m : KernelData) : Prop :=
  ∀ j < c.width, memByte m (c.call.rsp-296+BitVec.ofNat 64 j) = recordByte c c.call.mem 0 j

theorem records_start (c : CycleCtx) : Records c c.call.mem 0 := by
  intro k _ j _; simp

/-- The relative write frame and the byte-for-byte copy supplied by each real memcpy call. -/
structure CopyEffect (c : CycleCtx) (m out : KernelData) (dst src : BitVec 64) (len : Nat) : Prop where
  effect : ∃ pushed, KeptBytes m pushed [(c.call.rsp-304,8)] ∧ KeptBytes pushed out [(dst,len)] ∧
    ∀ j < len, memByte out (dst+BitVec.ofNat 64 j) = memByte pushed (src+BitVec.ofNat 64 j)

/-- Numeric bounds and separation for one chunk of up to 256 bytes. -/
structure Regions (c : CycleCtx) : Prop where
  stack : (c.call.rsp-304).toNat+312 ≤ Memory.userLimit
  tmpBase : (c.call.rsp-296).toNat = (c.call.rsp-304).toNat+8
  array : c.ar.toNat+8*(c.n+1) ≤ Memory.userLimit
  stackArray : NumDisjoint (c.call.rsp-304,312) (c.ar,8*(c.n+1))
  limit : ∀ k < c.n, (c.ptrs k).toNat+c.width ≤ Memory.userLimit
  stackRecord : ∀ k < c.n, NumDisjoint (c.call.rsp-304,312) (c.ptrs k,c.width)
  arrayRecord : ∀ k < c.n, NumDisjoint (c.ar,8*(c.n+1)) (c.ptrs k,c.width)
  distinct : ∀ k < c.n, ∀ i < c.n, k ≠ i → NumDisjoint (c.ptrs k,c.width) (c.ptrs i,c.width)

/-- Equality of the bytes of a whole range follows from the physical frame. -/
private theorem keptRead {m out : KernelData} {W : List Range} (frame : KeptBytes m out W)
    (inj : AllInjective m) {addr : BitVec 64} {size : Nat} (limit : addr.toNat+size ≤ Memory.userLimit)
    (apart : ∀ w ∈ W, w.1.toNat+w.2 ≤ Memory.userLimit ∧ NumDisjoint (addr,size) w) {j : Nat} (hj : j < size) :
    memByte out (addr+BitVec.ofNat 64 j) = memByte m (addr+BitVec.ofNat 64 j) := by
  have atJ := toNat_add_ofNat limit hj
  apply frame.bytes _ (by omega)
  intro w hw
  obtain ⟨lim,sep⟩ := apart w hw
  apply inj.apart (by omega) lim
  dsimp only [NumDisjoint] at sep ⊢
  omega

private theorem inStack {c} (r : Regions c) {a : BitVec 64} {len : Nat}
    (lo : (c.call.rsp-304).toNat ≤ a.toNat) (hi : a.toNat+len ≤ (c.call.rsp-304).toNat+312) :
    ∀ k < c.n, a.toNat+len ≤ Memory.userLimit ∧ NumDisjoint (c.ptrs k,c.width) (a,len) := by
  intro k hk; have h := r.stackRecord k hk; have := r.stack
  dsimp only [NumDisjoint] at h ⊢; omega

private theorem inArray {c} (r : Regions c) {a : BitVec 64} {len : Nat}
    (lo : c.ar.toNat ≤ a.toNat) (hi : a.toNat+len ≤ c.ar.toNat+8*(c.n+1)) :
    ∀ k < c.n, a.toNat+len ≤ Memory.userLimit ∧ NumDisjoint (c.ptrs k,c.width) (a,len) := by
  intro k hk; have h := r.arrayRecord k hk; have := r.array
  dsimp only [NumDisjoint] at h ⊢; omega

private theorem Records.kept {c m out i W} (h : Records c m i) (r : Regions c) (inj : AllInjective m)
    (frame : KeptBytes m out W)
    (away : ∀ w ∈ W, ∀ k < c.n, w.1.toNat+w.2 ≤ Memory.userLimit ∧ NumDisjoint (c.ptrs k,c.width) w) :
    Records c out i := fun k hk j hj =>
  (keptRead frame inj (r.limit k hk) (fun w hw => away w hw k hk) hj).trans (h k hk j hj)

theorem records_entry {c m} (r : Regions c) (inj : AllInjective c.call.mem)
    (frame : KeptBytes c.call.mem m [(c.call.rsp-304,304),(c.ar,8*(c.n+1))]) : Records c m 0 := by
  apply (records_start c).kept r inj frame
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact inStack r (Nat.le_refl _) (by dsimp only; omega)
  · exact inArray r (Nat.le_refl _) (Nat.le_refl _)

private theorem tmp_pc {c} (r : Regions c) (fit : c.width ≤ 256) :
    (c.call.rsp-296).toNat+c.width ≤ Memory.userLimit ∧
    (c.call.rsp-304).toNat+8 ≤ Memory.userLimit ∧ NumDisjoint (c.call.rsp-296,c.width) (c.call.rsp-304,8) := by
  have := r.tmpBase; have := r.stack; dsimp only [NumDisjoint]; omega

private theorem tmp_record {c} (r : Regions c) (fit : c.width ≤ 256) {i} (hi : i < c.n) :
    NumDisjoint (c.call.rsp-296,c.width) (c.ptrs i,c.width) := by
  have h := r.stackRecord i hi; have := r.tmpBase
  dsimp only [NumDisjoint] at h ⊢; omega

/-- The first memcpy saves every byte of record zero and preserves all records. -/
theorem saveFirst {c m out} (r : Regions c) (inj : AllInjective m) (fit : c.width ≤ 256)
    (positive : 0 < c.n) (h : Records c m 0) (copy : CopyEffect c m out (c.call.rsp-296) (c.ptrs 0) c.width) :
    SavedFirst c out ∧ Records c out 0 := by
  obtain ⟨p,push,dst,bytes⟩ := copy.effect
  have pc (k) (hk : k < c.n) := inStack r (a := c.call.rsp-304) (len := 8) (Nat.le_refl _) (by omega) k hk
  have hP := h.kept r inj push (by intro w hw; rw [List.mem_singleton] at hw; subst w; exact pc)
  constructor
  · intro j hj
    exact (bytes j hj).trans (by simpa only [recordByte,Nat.not_lt_zero,↓reduceIte] using hP 0 positive j hj)
  · apply hP.kept r (inj.of_space push.space) dst
    intro w hw; rw [List.mem_singleton] at hw; subst w
    have := r.tmpBase; exact inStack r (a := c.call.rsp-296) (len := c.width) (by omega) (by omega)

def source (c : CycleCtx) (i : Nat) := if i+1 < c.n then c.ptrs (i+1) else c.call.rsp-296

/-- At inner index i, the copy reads either the untouched next record or the
saved first record. Every other element and the temporary survive. -/
theorem copyNext {c m out i} (r : Regions c) (inj : AllInjective m) (fit : c.width ≤ 256)
    (hi : i < c.n) (h : Records c m i) (tmp : SavedFirst c m)
    (copy : CopyEffect c m out (c.ptrs i) (source c i) c.width) :
    Records c out (i+1) ∧ SavedFirst c out := by
  obtain ⟨p,push,dst,bytes⟩ := copy.effect
  have pc := tmp_pc r fit
  have pushTemp {j} (hj : j < c.width) := keptRead push inj pc.1 (by
    intro w hw; rw [List.mem_singleton] at hw; subst w; exact pc.2) hj
  have hP := h.kept r inj push (by
    intro w hw; rw [List.mem_singleton] at hw; subst w; exact inStack r (Nat.le_refl _) (by dsimp only; omega))
  have injP := inj.of_space push.space
  constructor
  · intro k hk j hj
    by_cases eq : k=i
    · subst k
      rw [ite_eq_left (Nat.lt_succ_self i)]
      unfold recordByte
      rw [bytes j hj]
      by_cases next : i+1 < c.n
      · rw [source,nextIndex,ite_eq_left next,ite_eq_left next]
        exact (hP (i+1) next j hj).trans (by rw [ite_eq_right (by omega : ¬ i+1 < i)]; rfl)
      · rw [source,nextIndex,ite_eq_right next,ite_eq_right next]
        exact (pushTemp hj).trans (tmp j hj)
    · have unchanged := keptRead dst injP (r.limit k hk) (by
        intro w hw; rw [List.mem_singleton] at hw; subst w; exact ⟨r.limit i hi,r.distinct k hk i hi eq⟩) hj
      exact unchanged.trans ((hP k hk j hj).trans (by
        by_cases prior : k<i <;> simp [prior,show k<i+1 ↔ k<i by omega]))
  · intro j hj
    have same := keptRead dst injP pc.1 (by
      intro w hw; rw [List.mem_singleton] at hw; subst w
      exact ⟨r.limit i hi,tmp_record r fit hi⟩) hj
    exact same.trans ((pushTemp hj).trans (tmp j hj))

/-- The inner pointer increment writes the array word ar[i], disjoint from
all payloads and the cycle temporary. -/
theorem increment {c m out i k} (r : Regions c) (inj : AllInjective m) (fit : c.width ≤ 256)
    (hi : i < c.n) (h : Records c m k) (tmp : SavedFirst c m)
    (frame : KeptBytes m out [(c.ar+BitVec.ofNat 64 (8*i),8)]) : Records c out k ∧ SavedFirst c out := by
  have addr := toNat_add_ofNat r.array (by omega : 8*i < 8*(c.n+1))
  constructor
  · apply h.kept r inj frame
    intro w hw; rw [List.mem_singleton] at hw; subst w
    exact inArray r (a := c.ar+BitVec.ofNat 64 (8*i)) (len := 8) (by omega) (by omega)
  · intro j hj
    refine (keptRead frame inj (tmp_pc r fit).1 ?_ hj).trans (tmp j hj)
    intro w hw; rw [List.mem_singleton] at hw; subst w
    have sep := r.stackArray
    have := r.tmpBase; have := r.array; dsimp only [NumDisjoint] at sep ⊢
    omega

def contentsSpec (code : CodeMap) : FnSpec KernelData :=
  { cycleSpec code with post := fun c o => (cycleSpec code).post c o ∧ (c.width ≤ 256 → Records c o.store c.n) }

end ProvableZdr.Llama2c.Cycle
