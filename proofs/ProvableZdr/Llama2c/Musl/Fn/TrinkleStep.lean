import ProvableZdr.Llama2c.Musl.Fn.TrinkleState

namespace ProvableZdr.Llama2c.Trinkle
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

structure From where
  v : Regs
  m : KernelData
  s : List (Frame KernelData)

def Table.passBound (t : Table) := 3*t.compareBound+40

structure Reach (src : From) (t : Table) (path : List Nat) (cost : Nat) (v : Regs)
    (m : KernelData) (dst : Thread KernelData) : Prop where
  steps : StepsLe image cost (block 4 Fn.trinkle.b4 src.v src.m src.s) dst
  state : State t m path
  frame : KeptBytes src.m m t.writes
  df : v[22]=src.v[22]
  controls : savedControls v=savedControls src.v

theorem Reach.same {src t p k v m q w z b} (h : Reach src t p k v m q)
    (step : StepsLe image b q z) (df : w[22]=v[22]) (ctrl : savedControls w=savedControls v) :
    Reach src t p (k+b) w m z := ⟨h.steps.trans step,h.state,h.frame,df.trans h.df,ctrl.trans h.controls⟩

theorem Reach.weaken {src t p k v m q b} (h : Reach src t p k v m q) (budget : k ≤ b) :
    Reach src t p b v m q := {h with steps := h.steps.mono budget}

theorem Reach.probe {src t p k v m u mask i j site w} (h : Reach src t p k v m (block site.src site.srcBody v m src.s))
    (q : Probe t u mask p.length i j site v m src.s w) (start : Layout t src.m)
    (sp : word v 4=t.sp) (length : p.length ≤ 22) (count : Counted t m p.length) :
    Reach src t p (k+t.compareBound) w (Site.memory v m site)
      (block (site.src+1) site.dstBody w (Site.memory v m site) src.s) ∧ Counted t (Site.memory v m site) p.length := by
  obtain ⟨state,save⟩ := afterProbe v site h.state sp length count
  exact ⟨⟨h.steps.trans q.steps,state,Table.retain _ _ _ start h.frame (probeFrame t v m site sp),
    q.result.df.trans h.df,q.result.controls.trans h.controls⟩,save⟩

def Table.beats (t : Table) (a b : Nat) := ¬ List.Lex (· < ·) (t.words a) (t.words b) ∧ t.words a≠t.words b
def CanAdvance (t : Table) (u prev : Tree) (trust : Bool) : Prop :=
  t.beats prev.root t.root.root ∧ (trust=true ∨ u.rank ≤ 1 ∨
    (List.Lex (· < ·) (t.words u.right.root) (t.words prev.root) ∧
     List.Lex (· < ·) (t.words u.left.root) (t.words prev.root)))

inductive Halt (t : Table) (u : Tree) (trust : Bool) : List Tree → Prop where
  | empty : Halt t u trust []
  | key {prev earlier} : ¬ t.beats prev.root t.root.root → Halt t u trust (prev::earlier)
  | right {prev earlier} : trust=false → 2 ≤ u.rank →
      ¬ List.Lex (· < ·) (t.words u.right.root) (t.words prev.root) → Halt t u trust (prev::earlier)
  | left {prev earlier} : trust=false → 2 ≤ u.rank →
      ¬ List.Lex (· < ·) (t.words u.left.root) (t.words prev.root) → Halt t u trust (prev::earlier)

noncomputable abbrev finishBlock (repair : Bool) (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :=
  if repair then block 21 Fn.trinkle.b21 v m s else block 20 Fn.trinkle.b20 v m s

inductive Pass (src : From) (t : Table) (u : Tree) (earlier : List Tree) (mask : Nat)
    (trust : Bool) (path : List Nat) : Prop where
  | stop {v m repair} : Reach src t path t.passBound v m (finishBlock repair v m src.s) →
      AtTree t u mask path.length v → Counted t m path.length → Halt t u trust earlier →
      repair = !trust → Pass src t u earlier mask trust path
  | move {prev rest nextMask v m} : earlier=prev::rest → Forest 21 prev rest nextMask →
      prev.endIdx=u.start → u.rank < prev.rank → CanAdvance t u prev trust →
      Reach src t (prev.root::path) t.passBound v m (block 4 Fn.trinkle.b4 v m src.s) →
      AtHead t prev nextMask (prev.root::path).length false v → Pass src t u earlier mask trust path

theorem keepCtrl {v w : Regs} (h : Keep v w) : savedControls w=savedControls v := h.2.2.2.2.2.2.2

theorem stopTest {src t u earlier mask trust path k v m}
    (atTest : Reach src t path k v m (block 19 Fn.trinkle.b19 v m src.s))
    (live : AtHead t u mask path.length trust v) (count : Counted t m path.length)
    (why : Halt t u trust earlier) (budget : k+2 ≤ t.passBound) : Pass src t u earlier mask trust path := by
  obtain ⟨w,step,regs,df⟩ := finishTest v m src.s
  rw [live.trusty] at step
  cases trust
  · simp only [Bool.false_eq_true,↓reduceIte] at step
    exact .stop (repair := true) ((atTest.same (StepsLe.blockAt lookup step
      (by decide : max 1 (Fn.trinkle.counts 19).length ≤ 2)) df (keepCtrl regs)).weaken budget)
      (live.toAtTree.keep regs) count why (by decide)
  · simp only [↓reduceIte,show (1 : BitVec 32) ≠ 0 by decide] at step
    exact .stop (repair := false) ((atTest.same (StepsLe.blockAt lookup step
      (by decide : max 1 (Fn.trinkle.counts 19).length ≤ 2)) df (keepCtrl regs)).weaken budget)
      (live.toAtTree.keep regs) count why rfl

theorem move {src t u prev rest nextMask trust path k v m}
    (ready : Reach src t path k v m (block 13 Fn.trinkle.b13 v m src.s)) (start : Layout t src.m)
    (forest : Forest 21 prev rest nextMask) (adjacent : prev.endIdx=u.start) (rankLT : u.rank<prev.rank)
    (live : AtTree t u (2^(prev.rank-u.rank)*nextMask+1) path.length v)
    (child : word v 3=cell t.base prev.root) (length : path.length < 22)
    (why : CanAdvance t u prev trust) (budget : k+25 ≤ t.passBound) :
    Pass src t u (prev::rest) (2^(prev.rank-u.rank)*nextMask+1) trust path := by
  let i : Fin 22 := ⟨path.length,length⟩
  have slot : nextSlot v=t.pathSlot path.length := by simp only [nextSlot,Table.pathSlot,live.sp,live.count]
  have out := afterAdvance ready.state length prev.root
  obtain ⟨w,steps,advanced⟩ := advance forest rankLT v m src.s live.low live.rank
    (slot ▸ ready.state.layout.write (.path i)) (live.sp ▸ ready.state.layout.read .high)
    (live.sp ▸ ready.state.layout.write .high) (live.sp ▸ ready.state.high)
    (by rw [live.sp,slot]; exact ready.state.layout.apart .high (.path i) (by intro eq; cases eq))
  simp only [savedPath,slot,child,live.sp] at steps
  refine .move rfl forest adjacent rankLT why
    ⟨(ready.steps.trans steps).mono budget,out.1,Table.retain _ _ _ start ready.frame out.2,
      advanced.df.trans ready.df,advanced.ctrl.trans ready.controls⟩ ?_
  refine ⟨⟨(congrArg (Value.get 64) advanced.sp).trans live.sp,advanced.head.trans child,
    advanced.rankReg,?_,advanced.lowWord⟩,?_⟩
  · rw [advanced.count,live.count,List.length_cons,BitVec.ofNat_add]; rfl
  · rw [advanced.trusty]; rfl

end ProvableZdr.Llama2c.Trinkle
