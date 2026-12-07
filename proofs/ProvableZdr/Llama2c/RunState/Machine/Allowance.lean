import ProvableZdr.Llama2c.RunState.Machine.Room
import ProvableZdr.Llama2c.Game.SiteIntervals
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ReceiptPrefix

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs LinuxUser LinuxUserProofs Spec Composition Composition.Concrete Mallocng

def allowanceBefore (f : Field) : Nat :=
  (([1264] ++ weights).map Budget.need).sum +
    ((Field.all.take (f.label - 1)).map (fun g => Budget.need g.bytes)).sum

/-- This bound also applies to receipts whose ghost heap differs from the one
    carried by the native invocation. -/
def EveryReceipt (l : Launch) (ds : List Decision) (pages : Nat) : Prop :=
  ∀ J ns k, Receipts l ds J ns k → J.dataPages ≤ pages

theorem nextAllowance {f next : Field} (later : next.label=f.label+1) :
    allowanceBefore next=allowanceBefore f+Budget.need f.bytes := by
  have order : Field.all.take f.label = Field.all.take (f.label-1) ++ [f] := by cases f <;> rfl
  have index : next.label-1=f.label := by omega
  simp only [allowanceBefore,index,order,List.map_append,List.map_cons,List.map_nil,List.sum_append,
    List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc]

/-- At a real first pop the final receipt must pay for an invocation that
    actually ends there. A travel suffix of positive length cannot skip it. -/
theorem everyReceiptAtPop {l start finish size prior} (actual : ReturnedCall l start finish (some size))
    (classify : ∀ {entry n}, ReturnedCall l entry finish n → n = some size ∧ EveryReceipt l entry prior) :
    EveryReceipt l finish (prior + Budget.need size) := by
  intro J ns k history
  generalize eqn : finish = endpoint at history
  induction history with
  | start =>
    subst finish
    obtain ⟨ds,nonempty,path⟩ := actual.interval
    exact (nonempty (List.append_eq_nil_iff.mp path.symm).2).elim
  | @travel ds H ns k paid turns gap ih =>
    cases turns with
    | nil => exact ih (by simpa using eqn)
    | cons d tail =>
      have gt : ds.length < finish.length := by rw [eqn]; simp
      exact (gap start finish [] (by simpa using eqn.symm) gt _ actual).elim
  | fixed previous returned old new charge _ =>
    subst finish
    obtain ⟨eqSize,bounded⟩ := classify returned
    cases Option.some.inj eqSize
    exact Nat.le_trans charge.1 (Nat.add_le_add_right (bounded _ _ _ previous) _)
  | encode previous returned old new charge _ =>
    subst finish
    obtain ⟨eqSize,bounded⟩ := classify returned
    cases Option.some.inj eqSize
    exact Nat.le_trans charge.1 (Nat.add_le_add_right (bounded _ _ _ previous) _)
  | free previous returned old new charge _ =>
    subst finish
    cases (classify returned).1

theorem EveryReceipt.travel {l ds turns pages} (old : EveryReceipt l ds pages)
    (gap : NoReturn l ds turns) : EveryReceipt l (ds++turns) pages := by
  intro J ns k history
  exact old J ns k (Llama2c.Main.BuildTokenizerSampler.receiptsBeforeGap history gap)

/-- The public calloc and the malloc trampoline it calls have the same request,
    even though their register layouts and physical decision prefixes differ. -/
private theorem siteAtProduct {l ds H pc} (f : Field) (at_ : AtPC l (atPrefix l ds) pc)
    (publicPc : pc = 0x406040 ∨ pc = 0x40639d)
    (request : (if pc=0x406040 then (reg (atPrefix l ds) .rdi).toNat * (reg (atPrefix l ds) .rsi).toNat
      else (reg (atPrefix l ds) .rdi).toNat) = f.elements*f.width)
    (account : HeapAt l ds H) (every : EveryReceipt l ds (allowanceBefore f))
    (data : CurrentDataLimit (atPrefix l ds).external) : SiteFacts l ds := by
  constructor
  · intro q selected _
    have eqPc := selected.rip.symm.trans at_.rip
    subst q
    dsimp only
    intro _
    refine ⟨⟨H,account⟩,?_⟩
    intro J recorded
    obtain ⟨ns,k,hist⟩ := recorded.history
    have pages := every _ _ _ hist
    have image := Launch.Foreign.dataPagesAtLaunch l.ok.loaded
    have base : J.dataBase ≤ 3 := recorded.base ▸ image
    refine ⟨recorded.inv.2.2.budget,?_⟩
    intro proc lim selected found
    have soft := data.soft selected found
    change 5368709120 ≤ lim.soft.toNat at soft
    change J.dataBase + J.dataPages + needPages _ ≤ lim.soft.toNat / 4096
    rw [request]
    have all : 3 + allowanceBefore f + needPages (f.elements * f.width) ≤ 5368709120 / 4096 := by
      cases f <;> decide +kernel
    omega
  · intro exitPC
    have pos := at_.rip.symm.trans exitPC.rip
    rcases publicPc with rfl|rfl <;> exact absurd pos (by decide)

theorem fieldSiteFacts {l ds H} (f : Field) (at_ : AtPC l (atPrefix l ds) 0x406040)
    (count : (reg (atPrefix l ds) .rdi).toNat = f.elements)
    (width : (reg (atPrefix l ds) .rsi).toNat = f.width)
    (account : HeapAt l ds H) (every : EveryReceipt l ds (allowanceBefore f))
    (data : CurrentDataLimit (atPrefix l ds).external) : SiteFacts l ds :=
  siteAtProduct f at_ (.inl rfl) (by rw [ite_eq_left rfl,count,width]) account every data

theorem innerMallocSiteFacts {l ds H} (f : Field) (at_ : AtPC l (atPrefix l ds) 0x40639d)
    (count : (reg (atPrefix l ds) .rdi).toNat = f.elements * f.width)
    (account : HeapAt l ds H) (every : EveryReceipt l ds (allowanceBefore f))
    (data : CurrentDataLimit (atPrefix l ds).external) : SiteFacts l ds :=
  siteAtProduct f at_ (.inr rfl) (by simpa only [ite_eq_right (by decide : (0x40639d : BitVec 64) ≠ 0x406040)] using count)
    account every data

end ProvableZdr.Llama2c.RunState.Machine
