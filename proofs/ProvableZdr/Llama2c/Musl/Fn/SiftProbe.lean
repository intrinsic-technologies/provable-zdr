import ProvableZdr.Llama2c.Musl.Fn.SiftLayout

namespace ProvableZdr.Llama2c.Sift
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

/-- The parent order and path length are unchanged until a child is selected. -/
structure Probing (t : Table) (u : Tree) (n : Nat) (v : Regs) : Prop where
  rank : (word v 3).setWidth 32 = BitVec.ofNat 32 u.rank
  countReg : word v 5 = BitVec.ofNat 64 n
  sp : word v 4 = t.sp
  cmp : word v 13 = 0x40c08c
  stride : word v 15 = -16

structure Children (t : Table) (u : Tree) (n : Nat) (v : Regs) : Prop extends Probing t u n v where
  rt : word v 12 = cell t.base u.right.root
  lf : word v 14 = cell t.base u.left.root

theorem Children.kept {t u n v w} (h : Children t u n v) (keep : Keep v w) : Children t u n w := by
  obtain ⟨r3,r4,r5,r12,r13,r14,r15,_⟩ := keep
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩ <;> simp only [word, r3, r4, r5, r12, r13, r14, r15] <;>
    first | exact h.rank | exact h.countReg | exact h.sp | exact h.cmp | exact h.stride | exact h.rt | exact h.lf

def Table.push (t : Table) (m : KernelData) (site : ComparisonSite) :=
  memStore m (t.scratch .pc) site.pc

theorem Layout.pushed {t m} (h : Layout t m) (site : ComparisonSite) : Layout t (t.push m site) :=
  h.kept (KeptBytes.store ..)

def cost (t : Table) (i j : Nat) := 7*(TokenOrder.comparison (t.words i) (t.words j)).1 + 30

private theorem probe {t u n v m i j} (site : ComparisonSite) (s : List (Frame KernelData))
    (layout : Layout t m) (live : Probing t u n v) (rd : site.reads v m)
    (args : site.arguments v m = (cell t.base i, cell t.base j))
    (rt : ComparisonSite.rightChild v site = cell t.base u.right.root)
    (lf : ComparisonSite.leftChild v m site = cell t.base u.left.root)
    (ir : t.root.start ≤ i ∧ i < t.root.endIdx) (jr : t.root.start ≤ j ∧ j < t.root.endIdx) :
    ∃ w, StepsLe image (cost t i j) (block site.src site.srcBody v m s)
      (block (site.src+1) site.dstBody w (t.push m site) s) ∧ Children t u n w ∧
      w[22] = v[22] ∧ savedControls w = savedControls v ∧
      (((word w 0).setWidth 32).msb = true ↔ List.Lex (· < ·) (t.words i) (t.words j)) := by
  have sr : Readable m (word v 4-8) 8 := live.sp ▸ layout.read .pc
  have sw : Writable code m (word v 4-8) 8 := live.sp ▸ layout.write .pc
  obtain ⟨w, run, sp, kept, lt, _⟩ := compare site v m s (t.words i) (t.words j) live.cmp
    (live.sp ▸ layout.context.read) (live.sp ▸ layout.context.value) rd sr sw
    (args ▸ layout.operand i ir.1 ir.2) (args ▸ layout.operand j jr.1 jr.2)
    (by rw [args,live.sp]; exact layout.separated i ir.1 ir.2 .pc)
    (by rw [args,live.sp]; exact layout.separated j jr.1 jr.2 .pc)
  rw [live.sp] at run
  refine ⟨w, run, ⟨⟨?_, kept.count.trans live.countReg, sp.trans live.sp,
    kept.comparator.trans live.cmp, kept.stride.trans live.stride⟩, kept.rt.trans rt, kept.lf.trans lf⟩,
    kept.df, kept.controls, ?_⟩
  · rw [kept.rank, live.rank]
  · simpa only [BitVec.msb_eq_toInt, decide_eq_true_eq] using lt

private theorem inTable {t u path} (p : Path t u path) :
    t.start ≤ u.root ∧ u.root < t.endIdx :=
  ⟨Nat.le_trans p.contains.1 u.root_inside.1, Nat.lt_of_lt_of_le u.root_inside.2 p.contains.2⟩

theorem probeLeft {t u path v m} (s : List (Frame KernelData))
    (layout : Layout t m) (pathOK : Path t.root u path) (branch : 2 ≤ u.rank)
    (regs : AtGuard t u path.length v) :
    ∃ w, StepsLe image (cost t t.root.root u.left.root) (block 7 Fn.sift.b7 v m s)
      (block 8 Fn.sift.b8 w (t.push m .rootLeft) s) ∧ Children t u path.length w ∧
      w[22] = v[22] ∧ savedControls w = savedControls v ∧
      (((word w 0).setWidth 32).msb = true ↔ List.Lex (· < ·) (t.words t.root.root) (t.words u.left.root)) := by
  have small : u.rank ≤ 21 := by
    have fuel := pathOK.bounds.2.2
    have bound := layout.rank
    cases path with
    | nil => cases pathOK
    | cons _ rest => simp only [List.length_cons] at fuel; omega
  obtain ⟨rd, args, rt, lf⟩ := firstOperands regs layout branch small
  exact probe .rootLeft s layout ⟨regs.rank, regs.countReg, regs.sp, regs.cmp, regs.stride⟩
    rd args rt lf t.root.root_inside (inTable (pathOK.left branch))

theorem probeRight {t u path v m} (s : List (Frame KernelData))
    (layout : Layout t m) (pathOK : Path t.root u path) (branch : 2 ≤ u.rank)
    (regs : Children t u path.length v) :
    ∃ w, StepsLe image (cost t t.root.root u.right.root) (block 9 Fn.sift.b9 v m s)
      (block 10 Fn.sift.b10 w (t.push m .rootRight) s) ∧ Children t u path.length w ∧
      w[22] = v[22] ∧ savedControls w = savedControls v ∧
      (((word w 0).setWidth 32).msb = true ↔ List.Lex (· < ·) (t.words t.root.root) (t.words u.right.root)) := by
  exact probe .rootRight s layout regs.toProbing (by unfold ComparisonSite.reads; rw [regs.sp]; exact layout.rootPtr.read)
    (by simp only [ComparisonSite.arguments, regs.sp, regs.rt, layout.rootPtr.value])
    regs.rt regs.lf t.root.root_inside (inTable (pathOK.right branch))

theorem probeChildren {t u path v m} (s : List (Frame KernelData))
    (layout : Layout t m) (pathOK : Path t.root u path) (branch : 2 ≤ u.rank)
    (regs : Children t u path.length v) :
    ∃ w, StepsLe image (cost t u.left.root u.right.root) (block 2 Fn.sift.b2 v m s)
      (block 3 Fn.sift.b3 w (t.push m .children) s) ∧ Children t u path.length w ∧
      w[22] = v[22] ∧ savedControls w = savedControls v ∧
      (((word w 0).setWidth 32).msb = true ↔ List.Lex (· < ·) (t.words u.left.root) (t.words u.right.root)) := by
  exact probe .children s layout regs.toProbing trivial (by simp only [ComparisonSite.arguments, regs.rt, regs.lf])
    regs.rt regs.lf (inTable (pathOK.left branch)) (inTable (pathOK.right branch))

end ProvableZdr.Llama2c.Sift
