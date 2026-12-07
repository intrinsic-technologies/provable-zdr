import ProvableZdr.Llama2c.Compute.Greedy.Site
import ProvableZdr.Llama2c.Img.Evals130
import ProvableZdr.Llama2c.Img.Evals133

namespace ProvableZdr.Llama2c.Compute.Greedy
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.chat
set_option maxRecDepth 16000

variable {img : Image KernelData} {π : Placement} (lookup : img.func "chat" = some (ir π))
private theorem selected (flag : Bool) (i old : BitVec 64) (n : Nat)
    (hi : i.toNat ≤ n) (ho : old.toNat < n) :
    (BitVec.setWidth 64 (if flag = true then i.setWidth 32 else old.setWidth 32)).toNat < n+1 := by
  cases flag <;> simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_setWidth]
  all_goals omega

include lookup

private theorem step (s : Site) (v : Regs) {m : KernelData} (i : Nat)
    (current : (word v 2).toNat = i) (best : (s.index v).toNat < i)
    (r : Readable m (word v 6 + (word v 2 <<< 2)) 4) (mx : MxcsrMasked v) :
    ∃ w, StepsLe img 8 (s.atPhase .scan π v m)
      (if word v 0 ≠ word v 2 + 1 then s.atPhase .scan π w m else s.atPhase .finish π w m) ∧
      word w 2 = word v 2 + 1 ∧ (s.index w).toNat < i+1 ∧
      word w 0 = word v 0 ∧ word w 6 = word v 6 ∧ SiteFrame s v w := by
  have br : ((!(cmpSpec (Value.get 64 v[0]) (Value.get 64 v[2] + 1)).ZF) = true) ↔
      word v 0 ≠ word v 2 + 1 := by rw [cmpSpec_ZF, Bool.not_eq_true', beq_eq_false_iff_ne]; rfl
  change Readable m (Value.get 64 v[6] + (Value.get 64 v[2] <<< 2)) 4 at r
  change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
  have run : ∃ w, (s.atPhase .scan π v m).blockStep img =
      .next (if word v 0 ≠ word v 2 + 1 then s.atPhase .scan π w m else s.atPhase .finish π w m) ∧
      word w 2 = word v 2 + 1 ∧ (s.index w).toNat < i+1 ∧
      word w 0 = word v 0 ∧ word w 6 = word v 6 ∧ SiteFrame s v w := by
    cases s <;> dsimp only [Site.atPhase, Site.body, Site.label, Site.index] at best ⊢
    all_goals rw [Thread.blockStep_enter lookup]
    all_goals first | rw [b18_eval] | rw [b41_eval]
    all_goals
      extract_lets
      simp only [r,mx,↓reduceIte, propext br]
      by_cases repeatLoop : word v 0 ≠ word v 2 + 1
      all_goals
        first | simp only [ite_eq_left repeatLoop] | simp only [ite_eq_right repeatLoop]
        simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup]
        refine ⟨?_, ?advance, ?_, ?bound, ?_, ?_, ?_⟩
        case advance => rfl
        case bound =>
          change (BitVec.setWidth 64 (if _ then BitVec.setWidth 32 _ else BitVec.setWidth 32 _)).toNat < _
          exact selected _ _ _ i (Nat.le_of_eq current) best
        all_goals first | rfl | exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,savedControls_mxOr2 rfl rfl⟩,by intro same; cases same <;> rfl⟩
  obtain ⟨w, move, rest⟩ := run
  refine ⟨w, StepsLe.blockAt lookup move ?_, rest⟩
  change max 1 (counts (s.label .scan)).length ≤ 8
  cases s <;> decide

/-- Starting after logit zero, each of the other 31,999 cells is visited once. The winning
token is always in the vocabulary, including when a comparison involves a NaN. -/
theorem scanFrame (s : Site) (v : Regs) {m : KernelData} (base : BitVec 64)
    (allLogits : Readable m base (4*32000)) (mx : MxcsrMasked v) (first : word v 2 = 1)
    (seed : s.index v = 0) (logits : word v 6 = base) (vocab : word v 0 = 32000) :
    ∃ w, StepsLe img (8*31999) (s.atPhase .scan π v m) (s.atPhase .finish π w m) ∧
      (s.index w).toNat < 32000 ∧ SiteFrame s v w := by
  have loop (remaining : Nat) (positive : 0 < remaining) (i : Nat) (sum : i + remaining = 32000)
      (u : Regs) (idx : word u 2 = BitVec.ofNat 64 i) (best : (s.index u).toNat < i)
      (ptr : word u 6 = base) (fin : word u 0 = 32000) (masks : MxcsrMasked u) :
      ∃ w, StepsLe img (8*remaining) (s.atPhase .scan π u m) (s.atPhase .finish π w m) ∧
        (s.index w).toNat < 32000 ∧ SiteFrame s u w := by
    induction remaining generalizing i u with
    | zero => omega
    | succ k ih =>
      have iNat : (word u 2).toNat = i := by rw [idx,BitVec.toNat_ofNat]; omega
      have offset : word u 2 <<< 2 = BitVec.ofNat 64 (4*i) := by
        rw [idx, BitVec.shiftLeft_eq_mul_twoPow, Nat.mul_comm 4 i, BitVec.ofNat_mul]; rfl
      have cell : Readable m (word u 6 + (word u 2 <<< 2)) 4 := by
        rw [ptr,offset]; apply allLogits.sub
        all_goals rw [toNat_add_ofNat allLogits.1 (by omega : 4*i < 4*32000)]; omega
      obtain ⟨w, move, inc, bound, endReg, baseReg, frame⟩ := step lookup s u i iNat best cell masks
      have nextIdx : word u 2 + 1 = BitVec.ofNat 64 (i+1) := by rw [idx,BitVec.ofNat_add]; rfl
      cases k with
      | zero =>
        have last : i+1 = 32000 := by omega
        have eq : word u 0 = word u 2 + 1 := by rw [fin,nextIdx,last]; rfl
        rw [ite_eq_right (not_not_intro eq)] at move
        exact ⟨w,move,last ▸ bound,frame⟩
      | succ k =>
        have neq : word u 0 ≠ word u 2 + 1 := by
          rw [fin,nextIdx]
          intro eq
          have hn := congrArg BitVec.toNat eq
          change 32000 = HMod.hMod (i+1) (2^64 : Nat) at hn
          omega
        rw [ite_eq_left neq] at move
        obtain ⟨z, tail, valid, kept⟩ := ih (by omega) (i+1) (by omega) w (inc.trans nextIdx)
          bound (baseReg.trans ptr) (endReg.trans fin) (MxcsrMasked.of_saved frame.controls masks)
        exact ⟨z, (move.trans tail).mono (by omega), valid, frame.trans kept⟩
  exact loop 31999 (by decide) 1 rfl v first (by rw [seed]; decide) logits vocab mx

theorem scan (s : Site) (v : Regs) {m : KernelData} (base : BitVec 64)
    (allLogits : Readable m base (4*32000)) (mx : MxcsrMasked v) (first : word v 2 = 1)
    (seed : s.index v = 0) (logits : word v 6 = base) (vocab : word v 0 = 32000) :
    ∃ w, StepsLe img (8*31999) (s.atPhase .scan π v m) (s.atPhase .finish π w m) ∧
      (s.index w).toNat < 32000 ∧ Frame v w := by
  obtain ⟨w,path,r,kept⟩ := scanFrame lookup s v base allLogits mx first seed logits vocab
  exact ⟨w,path,r,kept.toFrame⟩

end ProvableZdr.Llama2c.Compute.Greedy
