import ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel.ChatWalk

namespace ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.chat
open Compute.Greedy
set_option maxRecDepth 30000

private noncomputable abbrev img := Img.image
private noncomputable abbrev π := Img.place_chat
private theorem lookup : img.func "chat" = some (ir π) := Llama2c.ChatLoop.ForwardSite.lookup

/-- UCOMISS sets ZF and clears PF when comparing two positive zeros under either DAZ setting. -/
private theorem zeroFlags (mx : BitVec 32) : (ucomisFlags 32 mx 0 0).ZF = true ∧
    (ucomisFlags 32 mx 0 0).PF = false := by
  unfold ucomisFlags fpCompare fpCompareRun
  cases d : mxDaz mx <;> constructor <;> rfl'


private theorem ordered (s : Site) (v : Regs) {m : KernelData}
    (temp : memLoad m (word v 13 + 16) 32 = 0) (r : Readable m (word v 13 + 16) 4)
    (mx : MxcsrMasked v) :
    ∃ w, WalkLe 4 (s.atPhase .temperature π v m) (s.atPhase .ordered π w m) ∧
      w[19].truth = true ∧ word w 6 = word v 0 ∧ SiteFrame s v w := by
  change memLoad m (Value.get 64 v[13] + 16) 32 = 0 at temp
  change Readable m (Value.get 64 v[13] + 16) 4 at r
  change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
  have run : ∃ w, (s.atPhase .temperature π v m).blockStep img = .next (s.atPhase .ordered π w m) ∧
      w[19].truth = true ∧ word w 6 = word v 0 ∧ SiteFrame s v w := by
    cases s <;> dsimp only [Site.atPhase, Site.label, Site.body]
    all_goals rw [Thread.blockStep_enter lookup]
    all_goals first | rw [b14_eval] | rw [b37_eval]
    all_goals
      simp only [temp, mx, r, (zeroFlags _).1, (zeroFlags _).2, Bool.false_eq_true, ↓reduceIte,
        Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?advance, ?_, ?_, ?_⟩
      case advance => rfl
      all_goals first | rfl | exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,savedControls_mxOr rfl rfl⟩,by intro same; cases same <;> rfl⟩
  obtain ⟨w, move, rest⟩ := run
  refine ⟨w, phaseBlock (by intro h; cases h) move ?_, rest⟩
  change max 1 (counts (s.label .temperature)).length ≤ 4
  cases s <;> decide

private theorem equal (s : Site) (v : Regs) {m : KernelData} (zf : v[19].truth = true) :
    ∃ w, WalkLe 1 (s.atPhase .ordered π v m) (s.atPhase .init π w m) ∧
      word w 6 = word v 6 ∧ SiteFrame s v w := by
  have run : ∃ w, (s.atPhase .ordered π v m).blockStep img = .next (s.atPhase .init π w m) ∧
      word w 6 = word v 6 ∧ SiteFrame s v w := by
    cases s <;> dsimp only [Site.atPhase, Site.label, Site.body]
    all_goals rw [Thread.blockStep_enter lookup]
    all_goals first | rw [b15_eval] | rw [b38_eval]
    all_goals
      simp only [zf, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?advance, ?_, ?_⟩
      case advance => rfl
      all_goals first | rfl | exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,by intro same; cases same <;> rfl⟩
  obtain ⟨w, move, rest⟩ := run
  refine ⟨w, phaseBlock (by intro h; cases h) move ?_, rest⟩
  change max 1 (counts (s.label .ordered)).length ≤ 1
  cases s <;> decide

structure ScanEntry (s : Site) (base : BitVec 64) (w : Regs) : Prop where
  counter : word w 2 = 1
  seed : s.index w = 0
  logits : word w 6 = base
  vocab : word w 0 = 32000

private theorem seedScan (s : Site) (v : Regs) {m : KernelData}
    (size : memLoad m (word v 13) 32 = 32000) (sampler : Readable m (word v 13) 4)
    (logit : Readable m (word v 6) 4) :
    ∃ w, WalkLe 6 (s.atPhase .init π v m) (s.atPhase .alignment π w m) ∧
      ScanEntry s (word v 6) w ∧ SiteFrame s v w := by
  change memLoad m (Value.get 64 v[13]) 32 = 32000 at size
  change Readable m (Value.get 64 v[13]) 4 at sampler
  change Readable m (Value.get 64 v[6]) 4 at logit
  have branch : ((cmpSpec (32000 : BitVec 32) 1).ZF ||
      ((cmpSpec (32000 : BitVec 32) 1).SF != (cmpSpec (32000 : BitVec 32) 1).OF)) = false := by decide
  have run : ∃ w, (s.atPhase .init π v m).blockStep img = .next (s.atPhase .alignment π w m) ∧
      ScanEntry s (word v 6) w ∧ SiteFrame s v w := by
    cases s <;> dsimp only [Site.atPhase, Site.label, Site.body]
    all_goals rw [Thread.blockStep_enter lookup]
    all_goals first | rw [b16_eval] | rw [b39_eval]
    all_goals
      simp only [sampler, logit, size, branch, Bool.false_eq_true, ↓reduceIte,
        Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?advance, ?_, ?_⟩
      case advance => rfl
      · exact ⟨rfl,rfl,rfl,rfl⟩
      · exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,by intro same; cases same <;> rfl⟩
  obtain ⟨w, move, rest⟩ := run
  refine ⟨w, phaseBlock (by intro h; cases h) move ?_, rest⟩
  change max 1 (counts (s.label .init)).length ≤ 6
  cases s <;> decide

private theorem align (s : Site) (v : Regs) {m : KernelData} {base : BitVec 64} (h : ScanEntry s base v) :
    ∃ w, WalkLe 1 (s.atPhase .alignment π v m) (s.atPhase .scan π w m) ∧
      ScanEntry s base w ∧ SiteFrame s v w := by
  have run : ∃ w, (s.atPhase .alignment π v m).blockStep img = .next (s.atPhase .scan π w m) ∧
      ScanEntry s base w ∧ SiteFrame s v w := by
    cases s <;> dsimp only [Site.atPhase, Site.label, Site.body]
    all_goals rw [Thread.blockStep_enter lookup]
    all_goals first | rw [b17_eval] | rw [b40_eval]
    all_goals
      simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?advance, ?_, ?_⟩
      case advance => rfl
      · exact ⟨h.counter,h.seed,h.logits,h.vocab⟩
      · exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,by intro same; cases same <;> rfl⟩
  obtain ⟨w, move, rest⟩ := run
  refine ⟨w, phaseBlock (by intro h; cases h) move ?_, rest⟩
  change max 1 (counts (s.label .alignment)).length ≤ 1
  cases s <;> decide

/-- At both returns from forward, the frozen branches for unordered and nonzero temperature
fall through to the greedy scan. The logits can contain arbitrary binary32 values. -/
private theorem dispatchFrame (s : Site) (v : Regs) {m : KernelData}
    (temp : memLoad m (word v 13 + 16) 32 = 0) (r : Readable m (word v 13 + 16) 4)
    (vocab : memLoad m (word v 13) 32 = 32000) (sampler : Readable m (word v 13) 4)
    (first : Readable m (word v 0) 4) (mx : MxcsrMasked v) :
    ∃ w, WalkLe 12 (s.atPhase .temperature π v m) (s.atPhase .scan π w m) ∧
      ScanEntry s (word v 0) w ∧ SiteFrame s v w := by
  obtain ⟨a, aRun, zf, ap, af⟩ := ordered s v temp r mx
  obtain ⟨b, bRun, bp, bf⟩ := equal s (m := m) a zf
  have bs : word b 13 = word v 13 := congrArg (Value.get 64) (af.trans bf).r13
  have bl : word b 6 = word v 0 := bp.trans ap
  obtain ⟨c, cRun, entry, cf⟩ := seedScan s b (by simpa only [bs] using vocab)
    (by simpa only [bs] using sampler) (by simpa only [bl] using first)
  obtain ⟨w, wRun, ready, wf⟩ := align s (m := m) c (bl ▸ entry)
  exact ⟨w, ((aRun.trans bRun).trans cRun).trans wRun, ready, ((af.trans bf).trans cf).trans wf⟩

private theorem selected (flag : Bool) (i old : BitVec 64) (n : Nat)
    (hi : i.toNat ≤ n) (ho : old.toNat < n) :
    (BitVec.setWidth 64 (if flag = true then i.setWidth 32 else old.setWidth 32)).toNat < n+1 := by
  cases flag <;> simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_setWidth]
  all_goals omega


private theorem step (s : Site) (v : Regs) {m : KernelData} (i : Nat)
    (current : (word v 2).toNat = i) (best : (s.index v).toNat < i)
    (r : Readable m (word v 6 + (word v 2 <<< 2)) 4) (mx : MxcsrMasked v) :
    ∃ w, WalkLe 8 (s.atPhase .scan π v m)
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
  refine ⟨w, phaseBlock (by intro h; cases h) move ?_, rest⟩
  change max 1 (counts (s.label .scan)).length ≤ 8
  cases s <;> decide

/-- Starting after logit zero, each of the other 31,999 cells is visited once. The winning
token is always in the vocabulary, including when a comparison involves a NaN. -/
private theorem scanFrame (s : Site) (v : Regs) {m : KernelData} (base : BitVec 64)
    (allLogits : Readable m base (4*32000)) (mx : MxcsrMasked v) (first : word v 2 = 1)
    (seed : s.index v = 0) (logits : word v 6 = base) (vocab : word v 0 = 32000) :
    ∃ w, WalkLe (8*31999) (s.atPhase .scan π v m) (s.atPhase .finish π w m) ∧
      (s.index w).toNat < 32000 ∧ SiteFrame s v w := by
  have loop (remaining : Nat) (positive : 0 < remaining) (i : Nat) (sum : i + remaining = 32000)
      (u : Regs) (idx : word u 2 = BitVec.ofNat 64 i) (best : (s.index u).toNat < i)
      (ptr : word u 6 = base) (fin : word u 0 = 32000) (masks : MxcsrMasked u) :
      ∃ w, WalkLe (8*remaining) (s.atPhase .scan π u m) (s.atPhase .finish π w m) ∧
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
      obtain ⟨w, move, inc, bound, endReg, baseReg, frame⟩ := step s u i iNat best cell masks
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

/-- The entire inlined greedy sampling path after either call to forward. The only application
data it reads are the sampler's two fields and the 32,000 logits in the returned buffer. -/
theorem sampledWalk (s : Site) (v : Regs) {m : KernelData}
    (temp : memLoad m (word v 13 + 16) 32 = 0) (r : Readable m (word v 13 + 16) 4)
    (vocab : memLoad m (word v 13) 32 = 32000) (sampler : Readable m (word v 13) 4)
    (logits : Readable m (word v 0) (4*32000)) (mx : MxcsrMasked v) :
    ∃ w, WalkLe 256004 (s.atPhase .temperature Img.place_chat v m) (s.atPhase .finish Img.place_chat w m) ∧
      (s.index w).toNat < 32000 ∧ SiteFrame s v w := by
  have first : Readable m (word v 0) 4 := logits.sub (by omega) (by omega)
  obtain ⟨u, setup, h, frame⟩ := dispatchFrame s v temp r vocab sampler first mx
  obtain ⟨w, body, range, last⟩ := scanFrame s u (word v 0) logits (MxcsrMasked.of_saved frame.controls mx)
    h.counter h.seed h.logits h.vocab
  exact ⟨w, setup.trans body, range, frame.trans last⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel
