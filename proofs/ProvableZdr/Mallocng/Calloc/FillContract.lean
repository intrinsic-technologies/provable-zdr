import ProvableZdr.Mallocng.Calloc.FillSmall
import ProvableZdr.Mallocng.Calloc.FillLarge

namespace ProvableZdr.Mallocng.Calloc.Fill
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call StepsLe ExecWithin SatisfiesWithin KeptBytes)
open ProvableZdr.Llama2c.Musl.Stdio.FileClear (block lookup)

macro "take_block" s:ident r:ident : tactic => `(tactic|
  exact ((StepsLe.blockAt lookup $s (n:=12) (by decide)).exec $r).mono (by decide))

private theorem run7 {c m v} (e : Entry c) (h : Frame c m) (l : Live c v) (n : 62 < len c) :
    ∃ o, ExecWithin image 14 (block 7 Fn.memset.b7 v m) o ∧ Post c o := by
  obtain ⟨w,z,s,f,r⟩ := stage7 e h l n
  obtain ⟨o,run,post⟩ := finish e f r
  exact ⟨o,by take_block s run,post⟩

private theorem run6 {c m v} (e : Entry c) (h : Frame c m) (l : Live c v) (n : 30 < len c) :
    ∃ o, ExecWithin image 26 (block 6 Fn.memset.b6 v m) o ∧ Post c o := by
  obtain ⟨w,z,s,f,r⟩ := stage6 e h l n
  by_cases small : len c ≤ 62
  · rw [ite_eq_left small] at s
    obtain ⟨o,run,post⟩ := finish e f r
    exact ⟨o,by take_block s run,post⟩
  · rw [ite_eq_right small] at s
    obtain ⟨o,run,post⟩ := run7 e f r (Nat.lt_of_not_ge small)
    exact ⟨o,by take_block s run,post⟩

private theorem run5 {c m v} (e : Entry c) (h : Frame c m) (l : Live c v) (n : 14 < len c) :
    ∃ o, ExecWithin image 38 (block 5 Fn.memset.b5 v m) o ∧ Post c o := by
  obtain ⟨w,z,s,f,r⟩ := stage5 e h l n
  by_cases small : len c ≤ 30
  · rw [ite_eq_left small] at s
    obtain ⟨o,run,post⟩ := finish e f r
    exact ⟨o,by take_block s run,post⟩
  · rw [ite_eq_right small] at s
    obtain ⟨o,run,post⟩ := run6 e f r (Nat.lt_of_not_ge small)
    exact ⟨o,by take_block s run,post⟩

private theorem run4 {c m v} (e : Entry c) (h : Frame c m) (l : Live c v) (n : 6 < len c) :
    ∃ o, ExecWithin image 50 (block 4 Fn.memset.b4 v m) o ∧ Post c o := by
  obtain ⟨w,z,s,f,r⟩ := stage4 e h l n
  by_cases small : len c ≤ 14
  · rw [ite_eq_left small] at s
    obtain ⟨o,run,post⟩ := finish e f r
    exact ⟨o,by take_block s run,post⟩
  · rw [ite_eq_right small] at s
    obtain ⟨o,run,post⟩ := run5 e f r (Nat.lt_of_not_ge small)
    exact ⟨o,by take_block s run,post⟩

private theorem run3 {c m v} (e : Entry c) (h : Frame c m) (l : Live c v) (n : 2 < len c) :
    ∃ o, ExecWithin image 62 (block 3 Fn.memset.b3 v m) o ∧ Post c o := by
  obtain ⟨w,z,s,f,r⟩ := stage3 e h l n
  by_cases small : len c ≤ 6
  · rw [ite_eq_left small] at s
    obtain ⟨o,run,post⟩ := finish e f r
    exact ⟨o,by take_block s run,post⟩
  · rw [ite_eq_right small] at s
    obtain ⟨o,run,post⟩ := run4 e f r (Nat.lt_of_not_ge small)
    exact ⟨o,by take_block s run,post⟩

private theorem run2 {c m v} (e : Entry c) (h : Frame c m) (l : Live c v) (n : 0 < len c) :
    ∃ o, ExecWithin image 74 (block 2 Fn.memset.b2 v m) o ∧ Post c o := by
  obtain ⟨w,z,s,f,r⟩ := stage2 e h l n
  by_cases small : len c ≤ 2
  · rw [ite_eq_left small] at s
    obtain ⟨o,run,post⟩ := finish e f r
    exact ⟨o,by take_block s run,post⟩
  · rw [ite_eq_right small] at s
    obtain ⟨o,run,post⟩ := run3 e f r (Nat.lt_of_not_ge small)
    exact ⟨o,by take_block s run,post⟩

def spec : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ Entry c
  post := Post

theorem within : SatisfiesWithin image "memset" spec (fun _ => 600) := by
  rintro c _ _ ⟨⟨rfl,rfl⟩,e⟩
  obtain ⟨v,s,l⟩ := dispatch e
  have fr := KeptBytes.refl c.mem (writes c)
  have entered : Thread.enterFn image "memset" c.args c.mem [] = some (block 0 Fn.memset.b0 c.args c.mem) := by rw [Thread.enterFn_of_func lookup]; rfl
  by_cases small : len c ≤ 126
  · rw [ite_eq_left small] at s
    obtain ⟨w,t,r⟩ := empty_step (m:=c.mem) e l
    by_cases z : len c = 0
    · rw [ite_eq_left z] at t
      obtain ⟨o,ex,post⟩ := finish e fr r
      exact ⟨_,o,entered,((StepsLe.blockAt lookup s (n:=5) (by decide)).exec ((StepsLe.blockAt lookup t (n:=2) (by decide)).exec ex)).mono (by dsimp only; decide),post⟩
    · rw [ite_eq_right z] at t
      obtain ⟨o,ex,post⟩ := run2 e fr r (Nat.pos_of_ne_zero z)
      exact ⟨_,o,entered,((StepsLe.blockAt lookup s (n:=5) (by decide)).exec ((StepsLe.blockAt lookup t (n:=2) (by decide)).exec ex)).mono (by dsimp only; decide),post⟩
  · rw [ite_eq_right small] at s
    obtain ⟨u,m,t,f,r⟩ := large_start e fr l (Nat.lt_of_not_ge small)
    obtain ⟨o,ex,post⟩ := rep_run e f r (by unfold quads; omega)
    refine ⟨_,o,entered,((StepsLe.blockAt lookup s (n:=5) (by decide)).exec (t.exec ex)).mono ?_,post⟩
    have := e.small; dsimp only; unfold quads; omega

end ProvableZdr.Mallocng.Calloc.Fill
