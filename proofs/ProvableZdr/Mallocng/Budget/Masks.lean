import ProvableZdr.Mallocng.AllocSlot.ActivatedSlot
import ProvableZdr.Mallocng.AllocSlot.ActiveMem
import ProvableZdr.Mallocng.Budget.Charge
import ProvableZdr.Mallocng.AllocSlot.Select
import ProvableZdr.Mallocng.AllocSlot.PublishedRing
import ProvableZdr.Mallocng.AllocSlot.GroupPages

namespace ProvableZdr.Mallocng.Budget

open AllocSlot

private theorem sumMono {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- A single changed key can spend its allowance just once in a nodup list. -/
private theorem oneLoss {α β : Type} [DecidableEq β] {key : α → β} {b : β} {xs : List α}
    {f g : α → Nat} {loss : Nat} (uniq : (xs.map key).Nodup)
    (h : ∀ x ∈ xs, f x ≤ g x + if key x = b then loss else 0) :
    (xs.map f).sum ≤ (xs.map g).sum + loss := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have distinct := List.nodup_cons.mp uniq
    have hx := h x List.mem_cons_self
    have rest := fun y (hy : y ∈ xs) => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons]
    by_cases hit : key x = b
    · have tail : (xs.map f).sum ≤ (xs.map g).sum := by
        apply sumMono
        intro y hy
        have ne : key y ≠ b := fun eq => distinct.1 ((eq.trans hit.symm) ▸ List.mem_map_of_mem (f := key) hy)
        simpa [ne] using rest y hy
      simp only [hit, ite_true] at hx
      omega
    · have := ih distinct.2 rest
      simp only [ite_eq_right hit, Nat.add_zero] at hx
      omega

private theorem filterSum {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length = (xs.map fun x => (p x).toNat).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h, ih, Nat.add_comm]

/-- Clearing the actual ctz-selected bit can consume at most one reusable index. -/
theorem remaining_loss {g : Meta} (nz : g.avail ≠ 0) :
    maskSlots g ≤ maskSlots {g with avail := remainingAvail g} + 1 := by
  unfold maskSlots
  rw [filterSum, filterSum]
  apply oneLoss (key := id) (b := g.avail.ctz.toNat) (by simpa using List.nodup_range (n := 32))
  intro i hi
  by_cases hit : i = g.avail.ctz.toNat
  · simp only [id_eq, ite_eq_left hit]
    cases (g.avail ||| g.freed).getLsbD i <;> simp
  · have idx := List.mem_range.mp hi
    simp [id_eq, hit, remainingAvail, clearLow_eq _ nz, idx]

/-- The selected meta address is unique. Clipping each of the two class counts at 14
preserves the one-slot loss bound. -/
private theorem selectedNodup {H g} (unique : H.metaAddrs.Nodup) (hg : g ∈ H.metas) (nz : g.avail ≠ 0) :
    vacancies H ≤ vacancies (H.updMetas (setAvail g.addr (remainingAvail g))) + 1 := by
  let J := H.updMetas (setAvail g.addr (remainingAvail g))
  have bound (sc : Nat) : classSlots H.metas sc ≤ classSlots J.metas sc + (if g.sc = sc then 1 else 0) := by
    unfold classSlots
    simp only [J, HeapState.updMetas, List.map_map, Function.comp_def]
    apply oneLoss (key := Meta.addr) (b := g.addr) unique
    intro x hx
    by_cases eq : x.addr = g.addr
    · obtain rfl := inj_of_nodup_map unique hx hg eq
      simp only [setAvail, ↓reduceIte]
      change (if x.sc = sc then maskSlots x else 0) ≤
        (if x.sc = sc then maskSlots {x with avail := remainingAvail x} else 0) + (if x.sc = sc then 1 else 0)
      by_cases cls : x.sc = sc
      · simpa only [ite_eq_left cls] using remaining_loss nz
      · simp [cls]
    · simp [setAvail, eq]
  have a := bound 0
  have b := bound 1
  change min 14 _ + min 14 _ ≤ min 14 (classSlots J.metas 0) + min 14 (classSlots J.metas 1) + 1
  split at a <;> split at b <;> omega

theorem selected_vacancies {E H g} (wf : HeapWF E H) (hg : g ∈ H.metas) (nz : g.avail ≠ 0) :
    vacancies H ≤ vacancies (H.updMetas (setAvail g.addr (remainingAvail g))) + 1 :=
  selectedNodup (List.nodup_append.mp wf.metasNodup).1 hg nz

/-- An empty class ring has no reusable bits, even in unlinked metas of that class. -/
theorem empty_slots {E H sc} (wf : HeapWF E H) (empty : H.rings sc = []) :
    classSlots H.metas sc = 0 := by
  apply List.sum_eq_zero_iff_forall_eq_nat.mpr
  intro v hv
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hv
  split
  next cls =>
    have off : g.addr ∉ H.ringed := by
      intro h
      obtain ⟨other, _, member⟩ := List.mem_flatMap.mp h
      obtain ⟨_, x, hx, addr, index⟩ := wf.ringClass other g.addr member
      obtain rfl := wf.layout.meta_unique hg hx addr
      rw [← index, cls, empty] at member
      exact List.not_mem_nil member
    obtain ⟨a, f, _⟩ := wf.offRing g hg off
    simp [maskSlots, a, f]
  next => rfl

/-- Number of bits left in the actual masks of a newly published nested group. -/
theorem new_slots (addr base : BitVec 64) (sc last : Nat) (byte : BitVec 8) (bound : last < 32) :
    let g := newGroup addr base sc last last 0 byte
    maskSlots {g with avail := g.avail - 1} = last := by
  change ((List.range 32).filter fun i =>
    (((((2 : BitVec 32) <<< last) - 1) - 1) |||
      ((((2 : BitVec 32) <<< last) - 1) - (((2 : BitVec 32) <<< last) - 1))).getLsbD i).length = last
  exact (show ∀ k : Fin 32, ((List.range 32).filter fun i =>
    (((((2 : BitVec 32) <<< k.val) - 1) - 1) |||
      ((((2 : BitVec 32) <<< k.val) - 1) - (((2 : BitVec 32) <<< k.val) - 1))).getLsbD i).length = k.val by
    decide +kernel) ⟨last, bound⟩

theorem publish_vacancies {E H g} (wf : HeapWF E H) (cls : g.sc ≤ 1)
    (fresh : g.addr ∉ H.metaAddrs) (empty : H.rings g.sc = [])
    (filled : 14 ≤ maskSlots {g with avail := g.avail - 1}) :
    vacancies H + 14 ≤ vacancies (publishedHeap H g) := by
  let t := {g with avail := g.avail - 1}
  change vacancies H + 14 ≤ vacancies (queueState (consGroup H t) t)
  rw [queue_consGroup (g := t) fresh empty]
  have zero := empty_slots wf empty
  have classes (i : Nat) : classSlots (singletonHeap H t).metas i =
      (if g.sc = i then maskSlots t else 0) + classSlots H.metas i := rfl
  unfold vacancies
  rw [classes, classes]
  change 14 ≤ maskSlots t at filled
  rcases (show g.sc = 0 ∨ g.sc = 1 by omega) with eq | eq <;>
    rw [eq] at zero ⊢ <;> simp only [↓reduceIte] <;> omega

/-- Pointwise updates of links or of a parent class preserve both small-class totals. -/
theorem update_vacancies {H : HeapState} {f : Meta → Meta}
    (cls : ∀ x ∈ H.metas, (f x).sc = x.sc)
    (bits : ∀ x ∈ H.metas, x.sc ≤ 1 → (f x).avail ||| (f x).freed = x.avail ||| x.freed) :
    vacancies (H.updMetas f) = vacancies H := by
  have slots (c : Nat) (low : c ≤ 1) :
      classSlots (H.updMetas f).metas c = classSlots H.metas c := by
    unfold classSlots HeapState.updMetas
    rw [List.map_map]
    apply congrArg List.sum (List.map_congr_left _)
    intro x hx
    simp only [Function.comp_apply, cls x hx]
    by_cases same : x.sc = c
    · simp only [ite_eq_left same, maskSlots, bits x hx (same ▸ low)]
    · simp only [ite_eq_right same]
  unfold vacancies
  rw [slots 0 (by decide), slots 1 (by decide)]

private theorem activationNodup {H g} (unique : H.metaAddrs.Nodup) (hg : g ∈ H.metas) (empty : g.avail = 0) :
    vacancies (H.updMetas (activateMeta g.addr)) = vacancies H := by
  apply update_vacancies (fun x _ => congrArg (fun w : BitVec 64 => w.toNat / 64 % 64)
    (activateMeta_shape g.addr x).word)
  intro x hx _
  by_cases hit : x.addr = g.addr
  · obtain rfl := inj_of_nodup_map unique hx hg hit
    simp only [activateMeta, ↓reduceIte, ← BitVec.and_or_distrib_left,
      BitVec.or_not_self, BitVec.and_allOnes, empty]
    exact BitVec.zero_or.symm
  · simp [activateMeta, hit]

theorem activation_vacancies {E H g} (wf : HeapWF E H) (hg : g ∈ H.metas) (empty : g.avail = 0) :
    vacancies (H.updMetas (activateMeta g.addr)) = vacancies H :=
  activationNodup (List.nodup_append.mp wf.metasNodup).1 hg empty

/-- Activating the freed mask and taking its low bit loses one slot at most. -/
theorem activated_loss {E H g} (finish : HeapWF E (activatedHeap H g)) (hg : g ∈ H.metas)
    (empty : g.avail = 0) (bits : g.freed &&& actMask g ≠ 0) :
    vacancies H ≤ vacancies (activatedHeap H g) + 1 := by
  let y := activateMeta g.addr g
  let Y := H.updMetas (activateMeta g.addr)
  have unique := (List.nodup_append.mp finish.metasNodup).1
  change ((Y.updMetas (setAvail g.addr (remainingAvail y))).metaAddrs).Nodup at unique
  rw [HeapLayout.metaAddrs_updMetas (setAvail_shape _ _)] at unique
  have old := unique
  change (H.updMetas _).metaAddrs.Nodup at old
  rw [HeapLayout.metaAddrs_updMetas (activateMeta_shape _)] at old
  have bound := selectedNodup (H:=Y) (g:=y) unique (mem_updMetas hg)
    (show y.avail ≠ 0 by simpa [y,activateMeta] using bits)
  have eq := activationNodup old hg empty
  change vacancies Y = vacancies H at eq
  rw [←eq]
  simpa [y,Y,activatedHeap,activateMeta] using bound

theorem expanded_vacancies (H : HeapState) (g : Meta) (b : BitVec 8) :
    vacancies (activeState H g b) = vacancies H := by
  apply update_vacancies
  · intro x _; unfold withActiveAt; split <;> rfl
  · intro x _ _; unfold withActiveAt; split <;> rfl

theorem dequeue_vacancies (H : HeapState) (g : Meta) :
    vacancies (dequeueState H g) = vacancies H := by
  unfold dequeueState
  apply update_vacancies (fun x _ => congrArg (fun w : BitVec 64 => w.toNat / 64 % 64)
    (dequeueMeta_shape g x).word)
  intro x _ _
  unfold dequeueMeta
  split <;> (repeat' split) <;> rfl

theorem parentSelection_vacancies {E H g} (wf : HeapWF E H) (member : g ∈ H.metas)
    (large : 1 < g.sc) (mask : BitVec 32) :
    vacancies (H.updMetas (setAvail g.addr mask)) = vacancies H := by
  apply update_vacancies (fun x _ => congrArg (fun w : BitVec 64 => w.toNat / 64 % 64)
    (setAvail_shape g.addr mask x).word)
  intro x hx small
  have ne : x.addr ≠ g.addr := by
    intro eq
    obtain rfl := wf.layout.meta_unique member hx eq
    omega
  simp [setAvail, ne]

/-- A tokenizer group gets the table count, uses the nested full-active initialization,
and publishes the real decremented available mask. -/
theorem piecePublication {E H} (wf : HeapWF E H) (addr base : BitVec 64) (sc usage : Nat)
    (oldByte : BitVec 8) (cls : sc ≤ 1) (fresh : addr ∉ H.metaAddrs) (empty : H.rings sc = []) :
    let count := groupCount sc usage
    let g := newGroup addr base sc (count - 1) (count - 1) 0 oldByte
    vacancies H + 14 ≤ vacancies (publishedHeap H g) := by
  intro count g
  have size := (groupCount_facts sc usage (by omega)).2.1
  have floor := (pieceGroupCount sc usage cls).1
  change count ≤ 32 at size
  change 15 ≤ count at floor
  have bound : count - 1 < 32 := by omega
  have fields := newGroup_fields addr base (sc := sc) (last := count - 1) (active := count - 1)
    (pages := 0) oldByte (by omega) bound (Nat.le_refl _) (by decide)
  have clsEq : g.sc = sc := fields.1
  apply publish_vacancies wf (clsEq ▸ cls) fresh (clsEq ▸ empty)
  have bits := new_slots addr base sc (count - 1) oldByte bound
  change maskSlots {g with avail := g.avail - 1} = count - 1 at bits
  omega

end ProvableZdr.Mallocng.Budget
