import ProvableZdr.Llama2c.Musl.Fn.SiftPath

namespace ProvableZdr.Llama2c.Sift
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

def Table.longest (t : Table) : Nat → Nat
  | 0 => 0
  | i+1 => max (t.longest i) (t.words i).length

theorem Table.le_longest (t : Table) {i n : Nat} (inside : i < n) : (t.words i).length ≤ t.longest n := by
  induction n with
  | zero => omega
  | succ n ih =>
    change _ ≤ max _ _
    by_cases last : i = n
    · subst i; exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

def Table.comparisonBound (t : Table) := 7*t.longest t.root.endIdx + 30
def Table.iterationBound (t : Table) := 3*t.comparisonBound + 14

theorem cost_le (t : Table) {i j : Nat} (inside : i < t.root.endIdx) : cost t i j ≤ t.comparisonBound := by
  have commonBytes := TokenOrder.prefix_bound (t.words i) (t.words j)
  have length := t.le_longest inside
  unfold cost Table.comparisonBound; omega

/-- On exit EBX may name a different tree from the original one; RBP still counts
the path which musl passes to cycle. -/
structure AtCycle (t : Table) (n : Nat) (v : Regs) : Prop where
  countReg : word v 5 = BitVec.ofNat 64 n
  sp : word v 4 = t.sp

/-- The execution so far from a particular entry of the guard. -/
structure From where
  regs : Regs
  mem : KernelData
  stack : List (Frame KernelData)

structure Progress (src : From) (t : Table) (path : List Nat) (n : Nat)
    (v : Regs) (m : KernelData) (to_ : Thread KernelData) : Prop where
  steps : StepsLe image n (block 6 Fn.sift.b6 src.regs src.mem src.stack) to_
  layout : Layout t m
  stored : Recorded t m path
  kept : KeptBytes src.mem m t.writes
  df : v[22] = src.regs[22]
  controls : savedControls v = savedControls src.regs

private theorem Progress.local {src t path n v m start} (p : Progress src t path n v m start)
    {k finish w} (steps : StepsLe image k start finish) (df : w[22] = v[22])
    (control : savedControls w = savedControls v) : Progress src t path (n+k) w m finish :=
  ⟨p.steps.trans steps, p.layout, p.stored, p.kept, df.trans p.df, control.trans p.controls⟩

private theorem Progress.push {src t path n v m start} (p : Progress src t path n v m start)
    (initial : Layout t src.mem) (short : path.length ≤ 22) (site : ComparisonSite)
    {k finish w} (steps : StepsLe image k start finish) (df : w[22] = v[22])
    (control : savedControls w = savedControls v) : Progress src t path (n+k) w (t.push m site) finish :=
  ⟨p.steps.trans steps, p.layout.pushed site, p.stored.pushed p.layout short site,
    preserve initial p.kept (s := .pc) (KeptBytes.store ..), df.trans p.df, control.trans p.controls⟩

/-- Source-level decision justified by the signed results of the measured comparator. -/
def Stop (t : Table) (u : Tree) : Prop :=
  u.rank ≤ 1 ∨ (¬ List.Lex (· < ·) (t.words t.root.root) (t.words u.left.root) ∧
    ¬ List.Lex (· < ·) (t.words t.root.root) (t.words u.right.root))

def GoesTo (t : Table) (u child : Tree) : Prop :=
  2 ≤ u.rank ∧
    (List.Lex (· < ·) (t.words t.root.root) (t.words u.left.root) ∨
     List.Lex (· < ·) (t.words t.root.root) (t.words u.right.root)) ∧
    if List.Lex (· < ·) (t.words u.left.root) (t.words u.right.root) then child = u.right else child = u.left

/-- One loop pass either reaches the rotation call or returns to the guard at a
strictly smaller subtree with its root appended to the recorded machine path. -/
inductive Pass (src : From) (t : Table) (u : Tree) (path : List Nat) : Prop where
  | stop {v m} (run : Progress src t path t.iterationBound v m (block 11 Fn.sift.b11 v m src.stack))
      (atCycle : AtCycle t path.length v) (end_ : Stop t u) : Pass src t u path
  | descend {v m child} (run : Progress src t (child.root :: path) t.iterationBound v m
        (block 6 Fn.sift.b6 v m src.stack)) (atGuard : AtGuard t child (child.root :: path).length v)
      (pathOK : Path t.root child (child.root :: path)) (smaller : child.rank < u.rank)
      (choice : GoesTo t u child) : Pass src t u path

private theorem Progress.weaken {src t path n v m dest} (p : Progress src t path n v m dest)
    {N} (bound : n ≤ N) : Progress src t path N v m dest :=
  { p with steps := p.steps.mono bound }

private theorem chooseChild {src t u path v m n} (initial : Layout t src.mem)
    (p : Progress src t path n v m (block 2 Fn.sift.b2 v m src.stack))
    (regs : Children t u path.length v) (tree : Path t.root u path) (branch : 2 ≤ u.rank)
    (larger : List.Lex (· < ·) (t.words t.root.root) (t.words u.left.root) ∨
      List.Lex (· < ·) (t.words t.root.root) (t.words u.right.root))
    (room : n + t.comparisonBound + 8 ≤ t.iterationBound) : Pass src t u path := by
  have short := (tree.release_capacity initial.rank).1
  obtain ⟨w, cmp, children, df, ctrl, signed⟩ := probeChildren src.stack p.layout tree branch regs
  have q := p.push initial short .children cmp df ctrl
  obtain ⟨z, step, next, dfZ, ctrlZ, rec_, pathOK, layout, frame⟩ :=
    appendSelected src.stack q.layout tree branch children q.stored
  let child := if ((word w 0).setWidth 32).msb then u.right else u.left
  have few : cost t u.left.root u.right.root ≤ t.comparisonBound :=
    cost_le t (Nat.lt_of_lt_of_le u.left.root_inside.2 (tree.left branch).contains.2)
  have space : path.length < 22 := by
    have := tree.bounds.2.2; have := initial.rank; omega
  have done_ : Progress src t (child.root :: path) t.iterationBound z _
      (block 6 Fn.sift.b6 z _ src.stack) := {
    steps := (q.steps.trans step).mono (by omega), layout := layout, stored := rec_
    kept := preserve initial q.kept (s := .path ⟨path.length,space⟩) frame
    df := dfZ.trans q.df, controls := ctrlZ.trans q.controls }
  refine Pass.descend done_ next pathOK ?_ ⟨branch, larger, ?_⟩
  · obtain ⟨_,_,_,left,right⟩ := u.child_bounds branch
    unfold child; split <;> assumption
  · unfold child
    by_cases lt : List.Lex (· < ·) (t.words u.left.root) (t.words u.right.root)
    · rw [ite_eq_left lt, ite_eq_left (signed.mpr lt)]
    · rw [ite_eq_right lt, ite_eq_right (fun h => lt (signed.mp h))]

private theorem controls_kept {a b : Regs} (h : Keep a b) : savedControls b = savedControls a :=
  h.2.2.2.2.2.2.2

/-- One complete pass over the measured loop, including short-circuiting the second
root comparison when the first already establishes that a child is larger. -/
theorem pass (src : From) {t u path} (layout : Layout t src.mem) (tree : Path t.root u path)
    (atGuard : AtGuard t u path.length src.regs) (recorded : Recorded t src.mem path) :
    Pass src t u path := by
  have short := (tree.release_capacity layout.rank).1
  have small : u.rank ≤ 21 := by
    have since := tree.bounds.2.2; have := layout.rank
    cases path with
    | nil => cases tree
    | cons _ xs => simp only [List.length_cons] at since; omega
  have start : Progress src t path 0 src.regs src.mem (block 6 Fn.sift.b6 src.regs src.mem src.stack) :=
    ⟨StepsLe.refl .., layout, recorded, KeptBytes.refl .., rfl, rfl⟩
  obtain ⟨v, gate, kept, df⟩ := guard src.regs src.mem src.stack
  have atV := atGuard.kept kept
  rw [atGuard.test small] at gate
  by_cases leaf : u.rank ≤ 1
  · rw [ite_eq_left (by omega)] at gate
    have ready := start.local (StepsLe.blockAt lookup gate (by decide : max 1 (Fn.sift.counts 6).length ≤ 2))
      df (controls_kept kept)
    exact .stop (ready.weaken (by unfold Table.iterationBound; omega)) ⟨atV.countReg,atV.sp⟩ (Or.inl leaf)
  · rw [ite_eq_right (by omega)] at gate
    have branch : 2 ≤ u.rank := by omega
    have ready := start.local (StepsLe.blockAt lookup gate (by decide : max 1 (Fn.sift.counts 6).length ≤ 2))
      df (controls_kept kept)
    obtain ⟨left, rootL, childrenL, dfL, ctrlL, signedL⟩ := probeLeft src.stack layout tree branch atV
    have afterL := ready.push layout short .rootLeft rootL dfL ctrlL
    have costL := cost_le t (j := u.left.root) t.root.root_inside.2
    obtain ⟨p, testL, keepL, keptDF⟩ := rootResult true left (t.push src.mem .rootLeft) src.stack
    simp only [↓reduceIte] at testL
    by_cases negL : ((word left 0).setWidth 32).msb = true
    · rw [ite_eq_left negL] at testL
      have toChildren := afterL.local (StepsLe.blockAt lookup testL (by decide : max 1 (Fn.sift.counts 8).length ≤ 2))
        keptDF (controls_kept keepL)
      exact chooseChild layout toChildren (childrenL.kept keepL) tree branch (Or.inl (signedL.mp negL))
        (by unfold Table.iterationBound; omega)
    · rw [ite_eq_right negL] at testL
      have toRight := afterL.local (StepsLe.blockAt lookup testL (by decide : max 1 (Fn.sift.counts 8).length ≤ 2))
        keptDF (controls_kept keepL)
      obtain ⟨right, rootR, childrenR, dfR, ctrlR, signedR⟩ :=
        probeRight src.stack toRight.layout tree branch (childrenL.kept keepL)
      have afterR := toRight.push layout short .rootRight rootR dfR ctrlR
      have costR := cost_le t (j := u.right.root) t.root.root_inside.2
      obtain ⟨q, testR, keepR, keptDFR⟩ := rootResult false right _ src.stack
      simp only [Bool.false_eq_true, ↓reduceIte] at testR
      by_cases negR : ((word right 0).setWidth 32).msb = true
      · rw [ite_eq_left negR] at testR
        have toChildren := afterR.local (StepsLe.blockAt lookup testR (by decide : max 1 (Fn.sift.counts 10).length ≤ 2))
          keptDFR (controls_kept keepR)
        exact chooseChild layout toChildren (childrenR.kept keepR) tree branch (Or.inr (signedR.mp negR))
          (by unfold Table.iterationBound; omega)
      · rw [ite_eq_right negR] at testR
        have done_ := afterR.local (StepsLe.blockAt lookup testR (by decide : max 1 (Fn.sift.counts 10).length ≤ 2))
          keptDFR (controls_kept keepR)
        have final := childrenR.kept keepR
        exact .stop (done_.weaken (by unfold Table.iterationBound; omega)) ⟨final.countReg, final.sp⟩
          (Or.inr ⟨fun h => negL (signedL.mpr h), fun h => negR (signedR.mpr h)⟩)

end ProvableZdr.Llama2c.Sift
