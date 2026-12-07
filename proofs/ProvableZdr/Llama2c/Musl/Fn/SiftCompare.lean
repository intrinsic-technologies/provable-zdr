import ProvableZdr.Llama2c.Musl.Fn.Sift
import ProvableZdr.Llama2c.Musl.Fn.Bsearch

namespace ProvableZdr.Llama2c.Sift

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

inductive ComparisonSite where
  | rootLeft | rootRight | children

namespace ComparisonSite

def src : ComparisonSite → Nat
  | .rootLeft => 7 | .rootRight => 9 | .children => 2

noncomputable def srcBody : ComparisonSite → Placement → Body KernelData
  | .rootLeft => Fn.sift.b7 | .rootRight => Fn.sift.b9 | .children => Fn.sift.b2

noncomputable def dstBody : ComparisonSite → Placement → Body KernelData
  | .rootLeft => Fn.sift.b8 | .rootRight => Fn.sift.b10 | .children => Fn.sift.b3

def pc : ComparisonSite → BitVec 64
  | .rootLeft => 0x4103c7 | .rootRight => 0x4103db | .children => 0x410387

def leonardoAddr (v : Regs) (m : KernelData) : BitVec 64 :=
  memLoad m (word v 4 + 32) 64 + (((word v 3).setWidth 32).signExtend 64 <<< 3) - 16

def leftChild (v : Regs) (m : KernelData) (site : ComparisonSite) : BitVec 64 :=
  match site with
  | .rootLeft => word v 14 + (word v 15 - memLoad m (leonardoAddr v m) 64)
  | _ => word v 14

def rightChild (v : Regs) (site : ComparisonSite) : BitVec 64 :=
  match site with
  | .rootLeft => word v 14 + word v 15
  | _ => word v 12

def arguments (site : ComparisonSite) (v : Regs) (m : KernelData) : BitVec 64 × BitVec 64 :=
  match site with
  | .rootLeft => (memLoad m (word v 4 + 16) 64, leftChild v m site)
  | .rootRight => (memLoad m (word v 4 + 16) 64, word v 12)
  | .children => (word v 14, word v 12)

def reads (v : Regs) (m : KernelData) : ComparisonSite → Prop
  | .rootLeft => Readable m (word v 4 + 32) 8 ∧ Readable m (word v 4 + 16) 8 ∧
      Readable m (leonardoAddr v m) 8
  | .rootRight => Readable m (word v 4 + 16) 8
  | .children => True

end ComparisonSite

/-- The arithmetic and loads at the three comparator instructions, including the
two child heads which remain in callee-saved registers when the comparison returns. -/
structure CompareRegs (site : ComparisonSite) (v : Regs) (m : KernelData) (u : Regs) : Prop where
  rank : word u 3 = word v 3
  count : word u 5 = word v 5
  rt : word u 12 = ComparisonSite.rightChild v site
  comparator : word u 13 = word v 13
  lf : word u 14 = ComparisonSite.leftChild v m site
  stride : word u 15 = word v 15
  controls : savedControls u = savedControls v
  df : u[22] = v[22]

private theorem getLastPush {n i : Nat} (xs : Vector Value n) (x : Value)
    (hi : i < n+1) (last : i = n) : (xs.push x)[i]'hi = x := by
  subst i; exact Vector.getElem_push_last

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem enterComparison (site : ComparisonSite) (v : Regs) (m : KernelData)
    (s : List (Frame KernelData)) (target : word v 13 = 0x40c08c)
    (ctx : Readable m (word v 4 + 8) 8) (rd : site.reads v m)
    (push : Writable code m (word v 4 - 8) 8) :
    ∃ u, (block site.src site.srcBody v m s).blockStep image = .ofOption
        (Thread.enterFn image "wrapper_cmp" u (memStore m (word v 4 - 8) site.pc)
          (.call "sift" (site.src+1) (some ⟨64,site.pc⟩) :: s)) ∧
      word u 7 = (site.arguments v m).1 ∧ word u 6 = (site.arguments v m).2 ∧
      word u 2 = memLoad m (word v 4+8) 64 ∧ word u 4 = word v 4-8 ∧ CompareRegs site v m u := by
  have low : (Value.get 64 v[13]).toNat < Memory.userLimit := by
    change (word v 13).toNat < _; rw [target]; decide
  unfold word at target push ctx
  cases site <;> simp only [ComparisonSite.src, ComparisonSite.srcBody, ComparisonSite.reads] at rd ⊢
  all_goals
    rw [Thread.blockStep_enter lookup]
    first
    | rw [Fn.sift.b7_eval]
      obtain ⟨lp, root, le⟩ := rd
      erw [ite_eq_left lp, ite_eq_left ctx, ite_eq_left root, ite_eq_left le]
    | rw [Fn.sift.b9_eval]
      erw [ite_eq_left ctx, ite_eq_left rd]
    | rw [Fn.sift.b2_eval]
      erw [ite_eq_left ctx]
    erw [ite_eq_left ⟨push, low⟩, target]
    change ∃ u, Thread.transfer _ _ _ _ (.call _ _) = _ ∧ _
    refine ⟨?_, ?called, ?_⟩
    case called =>
      erw [Thread.transfer_call_fn]
      have last {n : Nat} (q : Vector Value n) (x : Value) : (q.push x)[Fin.last n] = x :=
        Vector.getElem_push_eq
      simp only [Option.map_some, last]
      rfl
    refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    all_goals
      simp (disch := decide) only [word, savedControls, Values.getElem_select, Fin.getElem_fin,
        Vector.getElem_push_lt, getLastPush, ComparisonSite.arguments, ComparisonSite.leftChild,
        ComparisonSite.rightChild, ComparisonSite.leonardoAddr] <;> rfl

/-- The wrapper has the same bytewise lexicographic result as compare_tokens. -/
def wrapperOrder : FnSpec KernelData where
  Ctx := TokenOrder.Context
  pre c v m := TokenOrder.spec.pre c v m ∧ word v 2 = 0x401560
  post c o := TokenOrder.spec.post c o ∧ o.values[22] = c.args[22]

theorem wrapper_order_within : SatisfiesWithin image "wrapper_cmp" wrapperOrder
    (fun c => 7 * (TokenOrder.comparison c.left c.right).1 + 19) := by
  rintro c _ _ ⟨⟨⟨rfl, rfl⟩, ret, a, b, left, right⟩, target⟩
  let d : Strcmp.Context := ⟨c.toCall, (TokenOrder.comparison c.left c.right).1,
    (TokenOrder.comparison c.left c.right).2⟩
  have ok : SortDispatch.wrapperSpec.pre d c.args c.mem := by
    refine ⟨⟨⟨rfl,rfl⟩, ret, a, b, TokenOrder.scan ?_ ?_⟩, target⟩
    · simpa using left
    · simpa using right
  obtain ⟨t, o, ent, run, ⟨returns, mem, value⟩, df⟩ := SortDispatch.wrapper_within_df d c.args c.mem ok
  refine ⟨t, o, ent, run, ⟨returns, mem, ?_⟩, df⟩
  rw [value]
  simpa [d] using TokenOrder.sign left.1 right.1

/-- One entire comparison, from the caller's loads through wrapper_cmp, compare_tokens
and strcmp, back at the signed result test with the saved PC as its only write. -/
theorem compare (site : ComparisonSite) (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (xs ys : List UInt8) (target : word v 13 = 0x40c08c)
    (context : Readable m (word v 4+8) 8) (ctx : memLoad m (word v 4+8) 64 = 0x401560)
    (rd : site.reads v m) (sr : Readable m (word v 4-8) 8) (sw : Writable code m (word v 4-8) 8)
    (left : Bsearch.Operand m (site.arguments v m).1 xs)
    (right : Bsearch.Operand m (site.arguments v m).2 ys)
    (apartL : Bsearch.separated m (site.arguments v m).1 xs (word v 4-8,8))
    (apartR : Bsearch.separated m (site.arguments v m).2 ys (word v 4-8,8)) :
    ∃ w, StepsLe image (7 * (TokenOrder.comparison xs ys).1 + 30)
      (block site.src site.srcBody v m s)
      (block (site.src+1) site.dstBody w (memStore m (word v 4-8) site.pc) s) ∧
      word w 4 = word v 4 ∧ CompareRegs site v m w ∧
      (((word w 0).setWidth 32).toInt < 0 ↔ List.Lex (· < ·) xs ys) ∧
      ((word w 0).setWidth 32 = 0 ↔ xs = ys) := by
  obtain ⟨u, called, a, b, closure, sp, kept⟩ := enterComparison site v m s target context rd sw
  let callMem := memStore m (word v 4-8) site.pc
  let c : TokenOrder.Context := ⟨⟨u, callMem⟩, xs, ys⟩
  have frame : KeptBytes m callMem [(word v 4-8,8)] := KeptBytes.store ..
  have saved : c.ret = site.pc := by
    change memLoad callMem (word u 4) 64 = _
    rw [sp]; exact memLoad_memStore_kernel code m _ (by decide) (by decide) _ sw
  have retain {p bs} (x : Bsearch.Operand m p bs) (ap : Bsearch.separated m p bs (word v 4-8,8)) :
      Bsearch.Operand callMem p bs :=
    x.kept frame (by simpa only [List.mem_singleton, forall_eq] using ap)
  have l := retain left apartL
  have r := retain right apartR
  have pre : wrapperOrder.pre c u callMem := by
    refine ⟨⟨⟨rfl,rfl⟩, ⟨?_, ?_⟩, ?_⟩, closure.trans ctx⟩
    · change Readable callMem (word u 4) 8; rw [sp]; exact frame.readable sr
    · change c.ret.toNat < _; rw [saved]; cases site <;> decide
    · rw [a, b]; exact ⟨l.ptr, r.ptr, l.str, r.str⟩
  obtain ⟨o, ⟨⟨ret, mem, lt, eq⟩, df⟩, resume⟩ := StepsLe.call wrapper_order_within lookup called pre
  have accepted : Frame.accepts (some ⟨64, site.pc⟩) o.tag = true := by rw [ret.1, saved]; cases site <;> rfl
  have ent : Thread.enter image "sift" (site.src+1) o.values o.store s =
      some (block (site.src+1) site.dstBody o.values o.store s) := by
    cases site <;> simp [Thread.enter_of_func lookup, Fn.sift.ir, ComparisonSite.src, ComparisonSite.dstBody]
  have run := resume _ accepted ent
  rw [mem] at run
  obtain ⟨tag, endSp, rank, count, rt, cmp, lf, stride, control⟩ := ret
  change word o.values 4 = word u 4 + 8 at endSp
  rw [sp, BitVec.sub_add_cancel] at endSp
  refine ⟨o.values, run.mono ?_, endSp, ⟨rank.trans kept.rank, count.trans kept.count,
    rt.trans kept.rt, cmp.trans kept.comparator, lf.trans kept.lf, stride.trans kept.stride,
    control.trans kept.controls, df.trans kept.df⟩, lt, eq⟩
  have n : max 1 (Fn.sift.counts site.src).length ≤ 10 := by cases site <;> decide +kernel
  change max 1 (Fn.sift.counts site.src).length + (7 * (TokenOrder.comparison xs ys).1 + 19 + 1) ≤ _
  omega

end ProvableZdr.Llama2c.Sift
