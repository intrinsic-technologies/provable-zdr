import ProvableZdr.Llama2c.BuildTokenizer.Machine.PieceRoom
import ProvableZdr.Llama2c.BuildTokenizer.BuildOpenSite

/-! The row's heap account for `build_tokenizer`: R's history before the
tokenizer, its three front requests (both tables and fopen's FILE), then the
amortized pieces. It discharges the builder's `AcctRules`. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open LinuxUser LinuxUserProofs Mallocng Composition Composition.Concrete ProvableZdr.Llama2c.Main.BuildTokenizerSampler Build

/-- The requests through the state, then `j` of the tokenizer's front requests. -/
def frontPrefix (j : Nat) : List Nat := throughState ++ ([256000,128000,1264].take j)

/-- R's history before the pieces, after `j` front requests. -/
structure FrontAccount (l : Launch) (H : HeapState) (j : Nat) : Prop where
  history : Budget.Ordinary (firstHeap l) H (frontPrefix j).reverse 0
  base : H.dataBase ≤ 3

private theorem frontSum (j : Nat) (hj : j ≤ 3) :
    ((frontPrefix j).reverse.map Budget.need).sum ≤ 1234145 := by
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> decide +kernel

theorem FrontAccount.room {l H j} (h : FrontAccount l H j) (le : j ≤ 3) {m : KernelData}
    (limit : TokDataLimit m) {need : Nat} (small : need ≤ 76000) : DataRoom m H need := by
  intro proc lim selected limits
  have a := h.history.allowance
  have zero : (firstHeap l).dataPages = 0 := rfl
  simp only [zero,Nat.zero_add,Nat.mul_zero,Nat.add_zero] at a
  have sum := frontSum j le
  have soft := limit proc lim selected limits
  change H.dataBase + H.dataPages + need ≤ lim.soft.toNat / 4096
  have := h.base
  omega

theorem frontNext (j : Nat) (hj : j < 3) :
    (frontPrefix (j+1)).reverse = frontRequest j :: (frontPrefix j).reverse := by
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl|rfl|rfl <;> rfl

theorem FrontAccount.step {l H J j r} (h : FrontAccount l H j) (hj : j < 3)
    (charge : Budget.CallCharge (some (frontRequest j)) r H J) (base : J.dataBase = H.dataBase) :
    FrontAccount l J (j+1) := by
  refine ⟨?_,base ▸ h.base⟩
  rw [frontNext j hj]
  exact .fixed h.history charge

theorem FrontAccount.done {l H} (h : FrontAccount l H 3) : PieceAccount l H 0 :=
  ⟨⟨H,h.history,.nil H⟩,h.base⟩

/-- The builder's account obligations, at the row's heap accounts. -/
theorem acctRules (l : Launch) (e : OpenEnv) (acct : e.acct = PieceAccount l)
    (front : e.front = FrontAccount l) : AcctRules e where
  room H k m a le limit need small := by
    rw [acct] at a
    exact a.room le (fun proc lim selected limits => limit proc lim selected limits) small
  step H J k r n a small ok charge base := by
    rw [acct] at a ⊢
    exact a.step small ok charge base
  frontRoom H j m a lt limit need small := by
    rw [front] at a
    exact a.room (by omega) limit small
  frontStep H J j r a lt charge base := by
    rw [front] at a ⊢
    exact a.step lt charge base
  frontDone H a := by
    rw [front] at a; rw [acct]
    exact a.done

end ProvableZdr.Llama2c.BuildTokenizer.Machine
