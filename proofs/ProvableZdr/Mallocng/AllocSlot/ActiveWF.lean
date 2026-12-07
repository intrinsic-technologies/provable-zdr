import ProvableZdr.Mallocng.AllocSlot.ActiveMem
import ProvableZdr.Mallocng.AllocMeta.Frame

/-! Well-formedness and the complete heap invariant after the active-index store. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (NumDisjoint AllInjective KeptBytes)

theorem activeState_wf {E H g} (wf : HeapWF E H) (hg : g ∈ H.metas) (b : BitVec 8)
    (grows : g.activeIdx < b.toNat % 32) (fits : b.toNat % 32 ≤ g.lastIdx) :
    HeapWF E (activeState H g b) := by
  let φ := withActiveAt g.addr b
  let X := activeState H g b
  have addresses := activeState_metaAddrs H g b
  have keepsIdx (x : Meta) (hx : x ∈ H.metas) : x.activeIdx ≤ (φ x).activeIdx := by
    by_cases hit : x.addr = g.addr
    · have eq := wf.layout.meta_unique hg hx hit; subst x
      simpa [φ, withActiveAt, Meta.activeIdx] using Nat.le_of_lt grows
    · simp [φ, withActiveAt, hit]
  have oldField : indexField g g.activeByte ∈ H.fields :=
    HeapState.mem_fields_group hg (by simp [indexField, HeapState.groupFieldsOf])
  have ranges {f : Field} (hf : f ∈ X.fields) : ∃ old ∈ H.fields, f.range = old.range := by
    rcases activeState_fields wf hg b hf with rfl | ⟨old, _⟩
    · exact ⟨_, oldField, rfl⟩
    · exact ⟨f, old, rfl⟩
  refine ⟨wf.init, fun h0 => absurd ((wf.empty h0).2.1 ▸ hg) List.not_mem_nil, wf.areaAligned,
    wf.areaRegion, wf.areasNodup, by rw [addresses]; exact wf.issued,
    by rw [addresses]; exact wf.metasNodup, wf.availCount, wf.availMeta, ?_, wf.boundsMap φ (fun _ => rfl), wf.reuseMap φ (fun _ _ safe => safe), ?_, ?_, wf.slotKeys,
    ?_, ?_, wf.freeLinked, wf.ringsNodup, ?_, ?_, ?_, wf.reserve, wf.reserveAligned, wf.brkOk,
    wf.regionsDisjoint, wf.regionsLow, wf.regionsForeign, wf.regionsCode, wf.regionsCtx, ?_,
    wf.allocsGroup, ?_, ?_, wf.staticApart, wf.regionsPos, wf.regionsAboveZero, wf.regionsBelowTaskSize⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨last, cls, free, masks, large⟩ := wf.metaOk x hx
    by_cases hit : x.addr = g.addr
    · have eq := wf.layout.meta_unique hg hx hit; subst x
      have new := (expand_masks masks b grows fits).1
      refine ⟨last, cls, free, ?_, large⟩
      rw [show withActiveAt g.addr b g = {g with activeByte := b} by simp [withActiveAt]]
      exact new
    · simpa [withActiveAt, hit] using wf.metaOk x hx
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨align, mapped, nested⟩ := wf.groupOk x hx
    refine ⟨align, mapped, fun zero => ?_⟩
    obtain ⟨s, hs, occ, base, p, hp, addr, cls, fits⟩ := nested zero
    exact ⟨s, hs, occ, base, φ p, List.mem_map_of_mem hp, addr, cls, fits⟩
  · intro s hs
    obtain ⟨x, hx, owner, geom⟩ := wf.slotOk s hs
    exact ⟨φ x, List.mem_map_of_mem hx, owner, ⟨geom.idxLe, geom.availClear, geom.freedClear,
      geom.hdrIdx, geom.ptrEq, geom.offsetLt, geom.inSlot, geom.classRange, geom.inMap,
      geom.user, geom.reservedLt32, geom.nested⟩⟩
  · intro sc a ha
    obtain ⟨cls, x, hx, addr, sx⟩ := wf.ringClass sc a ha
    exact ⟨cls, φ x, List.mem_map_of_mem hx, addr, sx⟩
  · intro sc i hi
    obtain ⟨x, hx, addr, prev, next⟩ := wf.ringLinked sc i hi
    exact ⟨φ x, List.mem_map_of_mem hx, addr, prev, next⟩
  · intro sc a ha y hy addr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact wf.ringTail sc a ha x hx addr
  · intro sc
    refine Nat.le_trans ?_ (wf.ringPartial sc)
    simp only [← List.countP_eq_length_filter]
    apply List.countP_mono_left
    intro a ha active
    obtain ⟨y, hy, h⟩ := List.any_eq_true.mp active
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨key, test⟩ := Bool.and_eq_true_iff.mp h
    have addr : x.addr = a := beq_iff_eq.mp key
    have lt : (φ x).activeIdx < x.lastIdx := of_decide_eq_true test
    exact List.any_eq_true.mpr ⟨x, hx, Bool.and_eq_true_iff.mpr
      ⟨beq_iff_eq.mpr addr, decide_eq_true (Nat.lt_of_le_of_lt (keepsIdx x hx) lt)⟩⟩
  · intro y hy off
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact wf.offRing x hx off
  · intro a ha f hf
    obtain ⟨old, memOld, eq⟩ := ranges hf
    rw [eq]; exact wf.allocsApart a ha old memOld
  · intro f hf
    obtain ⟨old, memOld, eq⟩ := activeState_zone hf
    obtain ⟨r, hr, kind, lo, hi⟩ := wf.groupZone old memOld
    have sub : Within f.range r.range := eq ▸ (show Within old.range r.range from ⟨lo, hi⟩)
    exact ⟨r, hr, kind, sub⟩
  · intro y hy f hf
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    rcases activeState_fields wf hg b hf with rfl | ⟨old, _⟩
    · rcases wf.headerExcl x hx _ oldField with eq | apart
      · have widths := congrArg Field.width eq; change 1 = 8 at widths; contradiction
      · exact Or.inr apart
    · exact wf.headerExcl x hx f old

theorem activeState_inv {E H g m} (inv : HeapInv E m H) (inj : AllInjective m) (hg : g ∈ H.metas)
    (b : BitVec 8) (grows : g.activeIdx < b.toNat % 32) (fits : b.toNat % 32 ≤ g.lastIdx) :
    HeapInv E (memStore m (g.group + 8) b) (activeState H g b) :=
  ⟨activeState_wf inv.1 hg b grows fits, activeState_mem inv.1 inv.2.1 inj hg b,
    (inv.2.2.of_kept (KeptBytes.store m (g.group + 8) b)).congr rfl rfl rfl rfl⟩

open X86Proofs.CFG X86Proofs.Lift X86Proofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs StepsLe word)

/-- The partially active singleton reaches the common activation path with its complete
heap invariant, a nonzero freed-and-active mask, and its group and meta registers intact. -/
theorem partial_group_inv {E H g} (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (inv : HeapInv E m H) (inj : AllInjective m) (hg : g ∈ H.metas) (cls : g.sc < 48)
    (codeEq : E.code = code) (incomplete : g.activeIdx < g.lastIdx)
    (owner : word v 10 = g.addr) (group : word v 8 = g.group)
    (index : word v 9 = BitVec.ofNat 64 g.activeIdx) :
    ∃ w j, j ≤ 168 ∧
      (let b := expandedByte g (g.activeIdx + 2 + j)
       let Y := activeState H g b
       let z := memStore m (g.group + 8) b
       let y := {g with activeByte := b}
       StepsLe image 4120 (blk 25 Fn.alloc_slot.b25 v m s) (blk 8 Fn.alloc_slot.b8 w z s) ∧
         HeapInv E z Y ∧ AllInjective z ∧ y ∈ Y.metas ∧ y.freed &&& actMask y ≠ 0 ∧
         word w 8 = y.group ∧ word w 10 = y.addr ∧ ExpandGroupKeeps v w) := by
  obtain ⟨w, j, hj, run, grows, fits, ⟨_, nonzero⟩, kept⟩ :=
    partial_group_run v m s inv.1 inv.2.1 hg cls codeEq incomplete owner group index
  let b := expandedByte g (g.activeIdx + 2 + j)
  have low := (expandedByte_fields g (g.activeIdx + 2 + j)).1
  have member : withActiveAt g.addr b g ∈ (activeState H g b).metas := List.mem_map_of_mem hg
  have same : withActiveAt g.addr b g = {g with activeByte := b} := by simp [withActiveAt]
  have k8 : w[8] = v[8] := by apply kept <;> decide
  have k10 : w[10] = v[10] := by apply kept <;> decide
  exact ⟨w, j, hj, run, activeState_inv inv inj hg b (low ▸ grows) (low ▸ fits),
    AllInjective.of_space (KeptBytes.store m (g.group + 8) b).space inj, same ▸ member, nonzero,
    (congrArg (Value.get 64) k8).trans group, (congrArg (Value.get 64) k10).trans owner, kept⟩

end ProvableZdr.Mallocng.AllocSlot
