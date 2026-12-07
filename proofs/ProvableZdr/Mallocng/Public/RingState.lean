import ProvableZdr.Mallocng.AllocSlot.RingTake
import ProvableZdr.Mallocng.Budget.Masks

namespace ProvableZdr.Mallocng.Malloc.Public
open AllocSlot

/-- Reusing a parent's ring leaves the issued-slot frontier and every other ring intact. -/
structure RingState (sc : Nat) (H J : HeapState) : Prop where
  metas : J.metaAddrs = H.metaAddrs
  free : J.freeAddrs = H.freeAddrs
  issued : ∀ a, H.Issued a → J.Issued a
  other : ∀ i, i ≠ sc → J.rings i = H.rings i

theorem RingState.refl (sc : Nat) (H : HeapState) : RingState sc H H :=
  ⟨rfl,rfl,fun _ => id,fun _ _ => rfl⟩

theorem RingState.trans {sc H J K} (ab : RingState sc H J) (bc : RingState sc J K) :
    RingState sc H K :=
  ⟨bc.metas.trans ab.metas,bc.free.trans ab.free,fun a h => bc.issued a (ab.issued a h),
    fun i ne => (bc.other i ne).trans (ab.other i ne)⟩

theorem RingState.unlisted {sc H J a} (h : RingState sc H J) :
    a ∉ H.metaAddrs++H.freeAddrs → a ∉ J.metaAddrs++J.freeAddrs := by
  rw [h.metas,h.free]
  exact id

theorem RingState.set (H : HeapState) (sc : Nat) (r : List (BitVec 64)) :
    RingState sc H (H.setRing sc r) :=
  ⟨rfl,rfl,fun _ => id,fun i ne => by simp [HeapState.setRing,ne]⟩

theorem RingState.update (H : HeapState) (sc : Nat) (f : Meta → Meta)
    (shape : ∀ x, SameShape x (f x)) : RingState sc H (H.updMetas f) :=
  ⟨HeapLayout.metaAddrs_updMetas shape,rfl,fun _ => id,fun _ _ => rfl⟩

theorem RingState.dequeue (H : HeapState) (g : Meta) : RingState g.sc H (dequeueState H g) :=
  (RingState.set _ _ _).trans (RingState.update _ _ _ (dequeueMeta_shape g))

theorem RingState.expand (H : HeapState) (g : Meta) (sc : Nat) (b : BitVec 8) :
    RingState sc H (activeState H g b) :=
  ⟨activeState_metaAddrs _ _ _,rfl,fun _ => id,fun _ _ => rfl⟩

theorem RingState.activate (H : HeapState) (g : Meta) (sc : Nat) : RingState sc H (activatedHeap H g) :=
  (RingState.update _ _ _ (activateMeta_shape _)).trans (RingState.update _ _ _ (setAvail_shape _ _))

theorem RingState.rotate {H m n J z sc} (steps : HeadRotations sc H m n J z) : RingState sc H J := by
  induction steps with
  | done => exact .refl _ _
  | step _ _ ih => exact (RingState.set _ _ _).trans ih

/-- Activation and selection of a recursive parent do not consume a tokenizer vacancy. -/
theorem parent_activated_vacancies {E H g} (wf : HeapWF E (activatedHeap H g))
    (member : g∈H.metas) (large : 1<g.sc) : Budget.vacancies (activatedHeap H g) = Budget.vacancies H := by
  let y := activateMeta g.addr g
  let P := H.updMetas (activateMeta g.addr)
  have unique := (List.nodup_append.mp wf.metasNodup).1
  change ((P.updMetas (setAvail g.addr (remainingAvail y))).metaAddrs).Nodup at unique
  rw [HeapLayout.metaAddrs_updMetas (setAvail_shape _ _)] at unique
  have old := unique
  change (H.updMetas _).metaAddrs.Nodup at old
  rw [HeapLayout.metaAddrs_updMetas (activateMeta_shape _)] at old
  have atParent : y∈P.metas := mem_updMetas member
  have sameAddr : y.addr=g.addr := (activateMeta_shape _ _).addr
  have sameClass : y.sc=g.sc := congrArg (fun w : BitVec 64 => w.toNat / 64 % 64) (activateMeta_shape g.addr g).word
  have active : Budget.vacancies P=Budget.vacancies H := by
    apply Budget.update_vacancies (fun x _ => congrArg (fun w : BitVec 64 => w.toNat / 64 % 64) (activateMeta_shape g.addr x).word)
    intro x hx small
    have ne : x.addr ≠ g.addr := by
      intro eq
      obtain rfl := inj_of_nodup_map old hx member eq
      omega
    simp [activateMeta,ne]
  apply Eq.trans _ active
  apply Budget.update_vacancies (fun x _ => congrArg (fun w : BitVec 64 => w.toNat / 64 % 64) (setAvail_shape _ _ x).word)
  intro x hx small
  have ne : x.addr ≠ g.addr := by
    intro eq
    obtain rfl := inj_of_nodup_map unique hx atParent (eq.trans sameAddr.symm)
    omega
  simp [setAvail,ne]

end ProvableZdr.Mallocng.Malloc.Public
