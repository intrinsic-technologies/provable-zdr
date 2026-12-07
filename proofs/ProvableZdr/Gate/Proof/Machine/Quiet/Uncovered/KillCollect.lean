import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillCalls
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Back
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Census.Rows.F4011a0P09

namespace ProvableZdr.Gate.Proof.QuietRest.ParentKill
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86
open Sub.Kept Sub.Pid1FdSources CallSetup Census Census.Prov

/-- RAX from the fork wrapper RET through the sign and zero tests. -/
def forkResult : Row where
  anchors := [Span.at 0x400216 [0x4037a5]]
  live := [⟨0x4037aa, 0x4037b9, []⟩]
  regs := [.rax]

/-- R13 carries the positive result through the three parent pipe closes and the deadline sleep. -/
def beforeKill : Row where
  anchors := [Span.at 0x4037b9]
  live := [⟨0x4037bc, 0x40385d, []⟩,
    ⟨0x400220, 0x400234, [0x4037d9]⟩, ⟨0x400220, 0x400234, [0x4037fd]⟩,
    ⟨0x400220, 0x400234, [0x403821]⟩, ⟨0x400330, 0x40034b, [0x403849]⟩]
  regs := [.r13]

set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem forkResult_closed : forkResult.closed = true := by kept_closed forkResult
theorem beforeKill_closed : beforeKill.closed = true := by kept_closed beforeKill

/-- A completed PID-1 call exposes its saved issuing PC even on a resume. -/
theorem saved_pc {e : Edge} {c : Call} (mi : MachineInv e.before)
    (call : e.call = some c) (who : c.tid = pid1) :
    ∃ ctx, Here e.before ctx ∧ (ctx.RIP.toNat, c.nr) ∈ Coverage.syscallRows := by
  have saved : ∃ task en, e.before.external.task? pid1 = some task ∧ Coverage.Carries task.phase en ∧
      (Engine.syscallNumber en.context).toNat = c.nr := by
    rcases Contracts.Attempt.call_cases call with ⟨_,d,_⟩ | ⟨_,d⟩
    · obtain ⟨ref, _, num, _⟩ := Contracts.Attempt.call_reply d call
      obtain ⟨_, got, ph⟩ := pendingSyscall_lookup ref
      exact ⟨_, _, who ▸ got, .inl ph, num.symm⟩
    · obtain ⟨_, t, en, wait, got, ph, num, _⟩ := Contracts.Attempt.call_resume d call
      exact ⟨t, en, who ▸ got, .inr (.inl ⟨wait, ph⟩), num.symm⟩
  obtain ⟨t,en,got,ph,num⟩ := saved
  exact ⟨_, .inr ⟨t,en,got,ph,rfl⟩, num ▸ (complete_row mi got ph 0).1⟩

/-- Obtain the allowed syscall numbers in the suffix certified by a register row. -/
theorem calls_on_spans {xs : List Span} {allowed : List Nat} {h pre : List Edge} {e : Edge}
    {post} {s : KernelState} (src : SourceFacts h s) (split : h = pre ++ e :: post)
    (stays : ∀ g x tail, post = g ++ x :: tail → ∀ ctx, Here x.before ctx →
      ReleasePC.reached ctx.RIP.toNat = true → ∃ p ∈ xs, onSpan (pre ++ e :: g) ctx p)
    (numbers : ∀ p ∈ xs, ∀ row ∈ Coverage.syscallRows, p.lo ≤ row.1 → row.1 ≤ p.hi → row.2 ∈ allowed) :
    ∀ x ∈ post, ∀ c, x.call = some c → c.tid = pid1 → c.nr ∈ allowed := by
  intro x mem c call who
  obtain ⟨g,tail,cut⟩ := List.append_of_mem mem
  have whole : h = (pre ++ e :: g) ++ x :: tail := by simp [split,cut]
  have atX := (src.past whole).1.1
  obtain ⟨ctx, here, row⟩ := saved_pc atX call who
  have reached : ∀ r ∈ Coverage.syscallRows, ReleasePC.reached r.1 = true := by decide +kernel
  obtain ⟨p,listed,lo,hi,_⟩ := stays g x tail cut ctx here (reached (ctx.RIP.toNat, c.nr) row)
  exact numbers p listed (ctx.RIP.toNat, c.nr) row lo hi

/-- At the collecting lane's MOV, R13 is the value copied at the fork's positive branch.
Every intervening parent call was a close or a sleep. -/
theorem arm_from_move {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (lo : 0x4037bc ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ 0x40385d) :
    ∃ pre e post v i, h = pre ++ e :: post ∧ Invariant installed pre e.before v ∧
      Control.selected e.before ∧ e.decision = .run i ∧ e.before.RIP = 0x4037b9 ∧
      s.regValue .r13 = e.before.regValue .rax ∧
      ∀ x ∈ post, ∀ c, x.call = some c → c.tid = pid1 → c.nr ∈ [3, 230] := by
  have held := beforeKill.holds_regs_src beforeKill_closed (by simp [beforeKill]) rfl (by simp [beforeKill]) inv src
  obtain ⟨pre,e,v,post,i,split,prior,dec,active,anchor,regs,_,stays,_⟩ :=
    held _ (here_capture on) ⟨⟨0x4037bc,0x40385d,[]⟩, by decide,
      lo,hi,List.nil_prefix⟩
  have ip : e.before.RIP = 0x4037b9 := by
    rcases anchor with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
    · have eq := List.mem_singleton.mp mem
      subst p
      exact BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    · cases bad
  have step := step_at inv split
  rw [dec] at step
  have r13 : e.after.regValue .r13 = e.before.regValue .rax :=
    (F4011a0P09.row4037b9.step prior.endpoint.refined.machine active ip step).1.writes
  exact ⟨pre,e,post,v,i,split,prior,active,dec,ip,(regs .r13 (by decide)).trans r13,
    calls_on_spans src split stays (by decide +kernel)⟩

end ProvableZdr.Gate.Proof.QuietRest.ParentKill
