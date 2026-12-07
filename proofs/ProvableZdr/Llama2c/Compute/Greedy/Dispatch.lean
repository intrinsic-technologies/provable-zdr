import ProvableZdr.Llama2c.Compute.Greedy.Site
import ProvableZdr.Llama2c.Img.Evals129
import ProvableZdr.Llama2c.Img.Evals130
import ProvableZdr.Llama2c.Img.Evals132

namespace ProvableZdr.Llama2c.Compute.Greedy
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.chat
set_option maxRecDepth 30000

/-- UCOMISS sets ZF and clears PF when comparing two positive zeros under either DAZ setting. -/
private theorem zeroFlags (mx : BitVec 32) : (ucomisFlags 32 mx 0 0).ZF = true ∧
    (ucomisFlags 32 mx 0 0).PF = false := by
  unfold ucomisFlags fpCompare fpCompareRun
  cases d : mxDaz mx <;> constructor <;> rfl'

variable {img : Image KernelData} {π : Placement} (lookup : img.func "chat" = some (ir π))
include lookup

private theorem ordered (s : Site) (v : Regs) {m : KernelData}
    (temp : memLoad m (word v 13 + 16) 32 = 0) (r : Readable m (word v 13 + 16) 4)
    (mx : MxcsrMasked v) :
    ∃ w, StepsLe img 4 (s.atPhase .temperature π v m) (s.atPhase .ordered π w m) ∧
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
  refine ⟨w, StepsLe.blockAt lookup move ?_, rest⟩
  change max 1 (counts (s.label .temperature)).length ≤ 4
  cases s <;> decide

private theorem equal (s : Site) (v : Regs) {m : KernelData} (zf : v[19].truth = true) :
    ∃ w, StepsLe img 1 (s.atPhase .ordered π v m) (s.atPhase .init π w m) ∧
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
  refine ⟨w, StepsLe.blockAt lookup move ?_, rest⟩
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
    ∃ w, StepsLe img 6 (s.atPhase .init π v m) (s.atPhase .alignment π w m) ∧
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
  refine ⟨w, StepsLe.blockAt lookup move ?_, rest⟩
  change max 1 (counts (s.label .init)).length ≤ 6
  cases s <;> decide

private theorem align (s : Site) (v : Regs) {m : KernelData} {base : BitVec 64} (h : ScanEntry s base v) :
    ∃ w, StepsLe img 1 (s.atPhase .alignment π v m) (s.atPhase .scan π w m) ∧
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
  refine ⟨w, StepsLe.blockAt lookup move ?_, rest⟩
  change max 1 (counts (s.label .alignment)).length ≤ 1
  cases s <;> decide

/-- At both returns from forward, the frozen branches for unordered and nonzero temperature
fall through to the greedy scan. The logits can contain arbitrary binary32 values. -/
theorem dispatchFrame (s : Site) (v : Regs) {m : KernelData}
    (temp : memLoad m (word v 13 + 16) 32 = 0) (r : Readable m (word v 13 + 16) 4)
    (vocab : memLoad m (word v 13) 32 = 32000) (sampler : Readable m (word v 13) 4)
    (first : Readable m (word v 0) 4) (mx : MxcsrMasked v) :
    ∃ w, StepsLe img 12 (s.atPhase .temperature π v m) (s.atPhase .scan π w m) ∧
      ScanEntry s (word v 0) w ∧ SiteFrame s v w := by
  obtain ⟨a, aRun, zf, ap, af⟩ := ordered lookup s v temp r mx
  obtain ⟨b, bRun, bp, bf⟩ := equal lookup s (m := m) a zf
  have bs : word b 13 = word v 13 := congrArg (Value.get 64) (af.trans bf).r13
  have bl : word b 6 = word v 0 := bp.trans ap
  obtain ⟨c, cRun, entry, cf⟩ := seedScan lookup s b (by simpa only [bs] using vocab)
    (by simpa only [bs] using sampler) (by simpa only [bl] using first)
  obtain ⟨w, wRun, ready, wf⟩ := align lookup s (m := m) c (bl ▸ entry)
  exact ⟨w, ((aRun.trans bRun).trans cRun).trans wRun, ready, ((af.trans bf).trans cf).trans wf⟩

theorem dispatch (s : Site) (v : Regs) {m : KernelData}
    (temp : memLoad m (word v 13 + 16) 32 = 0) (r : Readable m (word v 13 + 16) 4)
    (vocab : memLoad m (word v 13) 32 = 32000) (sampler : Readable m (word v 13) 4)
    (first : Readable m (word v 0) 4) (mx : MxcsrMasked v) :
    ∃ w, StepsLe img 12 (s.atPhase .temperature π v m) (s.atPhase .scan π w m) ∧
      ScanEntry s (word v 0) w ∧ Frame v w := by
  obtain ⟨w,path,r,kept⟩ := dispatchFrame lookup s v temp r vocab sampler first mx
  exact ⟨w,path,r,kept.toFrame⟩

end ProvableZdr.Llama2c.Compute.Greedy
