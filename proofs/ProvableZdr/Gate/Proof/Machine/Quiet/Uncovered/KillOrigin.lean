import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillCollect
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillForkBranch

namespace ProvableZdr.Gate.Proof.QuietRest.ParentKill
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86
open Sub.Kept Sub.Pid1FdSources CallSetup Census

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- Only the listed PID-1 calls may complete in this suffix. -/
def OnlyCalls (numbers : List Nat) (suffix : List Edge) : Prop :=
  ∀ x ∈ suffix, ∀ c, x.call = some c → c.tid = pid1 → c.nr ∈ numbers

private theorem only_append {numbers : List Nat} {earlier later : List Edge}
    (a : OnlyCalls numbers earlier) (b : OnlyCalls numbers later) : OnlyCalls numbers (earlier ++ later) := by
  intro x mem
  exact (List.mem_append.mp mem).elim (a x) (b x)

private theorem only_run {ns : List Nat} {e : Edge} {tail : List Edge} {i : StepInputs}
    (run : e.decision = .run i) (later : OnlyCalls ns tail) : OnlyCalls ns (e :: tail) := by
  intro x mem
  rcases List.mem_cons.mp mem with rfl | mem
  · intro c call
    simp [Edge.call,run] at call
  · exact later _ mem

/-- The positive result of the actual recorded fork and a suffix with no intervening wait or kill. -/
structure ForkResultAt (h : List Edge) (word : BitVec 64) (numbers : List Nat) : Prop where
  positive : 0 < word.toInt
  origin : ∃ pre x post c, h = pre ++ x :: post ∧ x.call = some c ∧ c.tid = pid1 ∧
    c.nr = 57 ∧ c.result = some word.toInt ∧ OnlyCalls numbers post

theorem fork_move_origin {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x4037b9) : ForkResultAt h (s.regValue .rax) [] := by
  refine ⟨fork_move_positive inv src sel pc, ?_⟩
  obtain ⟨pre,e,v,post,i,split,prior,run,on,anchor,regs,_,stays,_⟩ :=
    forkResult.holds_regs_src forkResult_closed (by simp [forkResult]) rfl (by simp [forkResult]) inv src
      _ (here_capture sel) ⟨⟨0x4037aa,0x4037b9,[]⟩, by decide, by change _ ≤ s.RIP.toNat; rw [pc]; decide,
        by change s.RIP.toNat ≤ _; rw [pc]; decide, List.nil_prefix⟩
  have ret : e.before.RIP.toNat = 0x400216 := by
    rcases anchor with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
    · have eq := List.mem_singleton.mp mem
      subst p
      exact Nat.le_antisymm hi lo
    · cases bad
  have step := step_at inv split
  rw [run] at step
  have kept : e.after.regValue .rax = e.before.regValue .rax := reg_kept (by decide +kernel) prior on ret step
  have back : s.regValue .rax = e.before.regValue .rax := (regs .rax (by decide)).trans kept
  obtain ⟨seed,f,rest,c,cut,called,who,nr,val,quiet⟩ := fork_at_ret prior (src_at src split) on ret
  have no : OnlyCalls [] rest := fun y mem c hit parent => ((quiet y mem c hit) parent).elim
  refine ⟨seed,f,rest ++ e :: post,c,by simp [split,cut],called,who,nr,by rw [back]; exact val,?_⟩
  exact only_append no (only_run run (calls_on_spans src split stays (by decide +kernel)))

/-- On first arrival in the deadline kill lane the current carrier is the positive PID of a
recorded fork. The parent could only complete pipe closes and deadline sleeps in between. -/
theorem arm_origin {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (lo : 0x4037bc ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ 0x40385d) :
    ForkResultAt h (s.regValue .r13) [3, 230] := by
  obtain ⟨pre,e,post,v,i,split,prior,on,run,move,word,numbers⟩ := arm_from_move inv src sel lo hi
  have seed := fork_move_origin prior (src_at src split) on (by rw [move]; decide)
  obtain ⟨g,f,rest,c,cut,call,who,nr,value,quiet⟩ := seed.origin
  rw [word]
  refine ⟨seed.positive, g,f,rest ++ e :: post,c,by simp [split,cut],call,who,nr,value,?_⟩
  apply only_append _ (only_run run numbers)
  exact fun y mem c hit pid => (List.not_mem_nil (quiet y mem c hit pid)).elim

theorem collect_origin {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x40385d) : ForkResultAt h (s.regValue .r13) [3, 230] :=
  arm_origin inv src sel (by rw [pc]; decide) (Nat.le_of_eq pc)

end ProvableZdr.Gate.Proof.QuietRest.ParentKill
