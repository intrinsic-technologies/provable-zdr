import ProvableZdr.Llama2c.Musl.Fn.SiftProbe

namespace ProvableZdr.Llama2c.Sift
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

def pathSlot (t : Table) (i : Nat) := t.sp+48 + (BitVec.ofNat 64 i <<< 3)

/-- The machine array is chronological. The logical path puts the most recent child first. -/
def Recorded (t : Table) (m : KernelData) : List Nat → Prop
  | [] => True
  | j :: earlier => memLoad m (pathSlot t earlier.length) 64 = cell t.base j ∧ Recorded t m earlier

theorem Recorded.kept {t m m' path spot} (h : Recorded t m path) (layout : Layout t m)
    (k : KeptBytes m m' [(t.scratch spot,8)]) (length : path.length ≤ 22)
    (outside : ∀ i : Fin 22, i.val < path.length → Scratch.path i ≠ spot) : Recorded t m' path := by
  induction path with
  | nil => trivial
  | cons j rest ih =>
    obtain ⟨last, prev⟩ := h
    have small : rest.length < 22 := by simp only [List.length_cons] at length; omega
    let i : Fin 22 := ⟨rest.length,small⟩
    have keep : memLoad m' (pathSlot t rest.length) 64 = memLoad m (pathSlot t rest.length) 64 :=
      k.load (n := 64) (layout.read (.path i)).1 (by
        simpa only [List.mem_singleton, forall_eq, i, Table.scratch, pathSlot, Nat.reduceDiv] using layout.apart (.path i) spot (outside i (by simp [i])))
    exact ⟨keep.trans last, ih prev (by omega) (fun n hn => outside n (by simp; omega))⟩

theorem Recorded.pushed {t m path} (h : Recorded t m path) (layout : Layout t m)
    (length : path.length ≤ 22) (site : ComparisonSite) : Recorded t (t.push m site) path :=
  h.kept layout (KeptBytes.store ..) length (by intro _ _ no; cases no)

/-- Each descent writes one new word, leaving every previous recorded root intact. -/
theorem Recorded.append {t m path} (h : Recorded t m path) (layout : Layout t m)
    (length : path.length < 22) (child : Nat) :
    Recorded t (memStore m (pathSlot t path.length) (cell t.base child)) (child :: path) := by
  let i : Fin 22 := ⟨path.length,length⟩
  refine ⟨memLoad_memStore_kernel code _ _ (by decide) (by decide) _ (layout.write (.path i)), ?_⟩
  exact h.kept layout (spot := .path i) (KeptBytes.store ..) (by omega) (by
    intro j small equal
    have same : j.val = i.val := congrArg Fin.val (Scratch.path.inj equal)
    exact (Nat.ne_of_lt small) same)

def Table.writes (t : Table) : List Range :=
  (t.scratch .pc, 8) :: List.ofFn (fun i : Fin 22 => (t.scratch (.path i), 8))

theorem Table.writes_mem (t : Table) (s : Scratch) : (t.scratch s, 8) ∈ t.writes := by
  cases s with
  | pc => exact .head _
  | path i =>
    apply List.Mem.tail
    exact List.mem_ofFn.mpr ⟨i, rfl⟩

theorem preserve {t m₀ m m' s} (layout : Layout t m₀) (before : KeptBytes m₀ m t.writes)
    (k : KeptBytes m m' [(t.scratch s,8)]) : KeptBytes m₀ m' t.writes :=
  before.extend k (t.writes_mem s) (Nat.le_refl _) (Nat.le_refl _) (layout.read s).1

theorem stepRank (n : Nat) (branch : 2 ≤ n) (small : n ≤ 21) (right : Bool) :
    BitVec.ofNat 32 n - (if right then 2 else 1) = BitVec.ofNat 32 (n - (if right then 2 else 1)) := by
  cases right <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact BitVec.ofNat_sub_ofNat_of_le _ 1 (by decide) (by omega)
  · exact BitVec.ofNat_sub_ofNat_of_le _ 2 (by decide) branch

/-- Both child-selection arms return to the guard with the next tree, order and path length. -/
theorem appendSelected {t u path v m} (s : List (Frame KernelData))
    (layout : Layout t m) (p : Path t.root u path) (branch : 2 ≤ u.rank)
    (regs : Children t u path.length v) (stored : Recorded t m path) :
    let child := if ((word v 0).setWidth 32).msb then u.right else u.left
    let m' := memStore m (pathSlot t path.length) (cell t.base child.root)
    ∃ w, StepsLe image 8 (block 3 Fn.sift.b3 v m s) (block 6 Fn.sift.b6 w m' s) ∧
      AtGuard t child (child.root :: path).length w ∧ w[22] = v[22] ∧
      savedControls w = savedControls v ∧ Recorded t m' (child.root :: path) ∧
      Path t.root child (child.root :: path) ∧ Layout t m' ∧
      KeptBytes m m' [(pathSlot t path.length,8)] := by
  have fuel := p.bounds.2.2
  have bound := layout.rank
  have short : path.length < 22 := by omega
  let i : Fin 22 := ⟨path.length,short⟩
  have ar : arSlot v = t.sp+24 := by unfold arSlot; rw [regs.sp]
  have slot : nextSlot v m = pathSlot t path.length := by
    unfold nextSlot pathSlot
    rw [ar, layout.ar.value, regs.countReg]; rfl
  obtain ⟨w, run, save, delta, head, advance⟩ :=
    descend v m s (ar ▸ layout.ar.read) (slot ▸ layout.write (.path i))
  have small : u.rank ≤ 21 := by
    cases path with
    | nil => cases p
    | cons _ xs => simp only [List.length_cons] at fuel; omega
  have dx := stepRank u.rank branch small ((word v 0).setWidth 32).msb
  have rsp : word w 4 = t.sp := (congrArg (Value.get 64) save.sp).trans regs.sp
  have cmp : word w 13 = 0x40c08c := (congrArg (Value.get 64) save.comparator).trans regs.cmp
  have stride : word w 15 = -16 := (congrArg (Value.get 64) save.stride).trans regs.stride
  have count : word w 5 = BitVec.ofNat 64 (path.length+1) := by
    rw [advance, regs.countReg, BitVec.ofNat_add]; rfl
  cases sign : ((word v 0).setWidth 32).msb
  all_goals
    simp only [sign, Bool.false_eq_true, ↓reduceIte, slot, regs.rt, regs.lf, regs.rank] at run head delta dx ⊢
    refine ⟨w, run, ⟨delta.trans dx, count, rsp, head, cmp, stride⟩, save.df, save.controls,
      stored.append layout short _, ?_, layout.kept (s := .path i) (KeptBytes.store ..), KeptBytes.store ..⟩
    first | exact p.left branch | exact p.right branch

end ProvableZdr.Llama2c.Sift
