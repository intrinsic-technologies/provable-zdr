import ProvableZdr.Gate.Proof.Sub.MTruncate.OverflowScanStep
import ProvableZdr.Gate.Proof.Machine.Quiet.RestPid1Pipes

namespace ProvableZdr.Gate.Proof.Sub.MTruncate.OverflowScan
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov Kept

/-- A selected six-word scan exit occurred strictly after an overflowing clock reply. -/
def Scanned (h : List Edge) : Prop :=
  ∃ pre e tail, h = pre ++ e :: tail ∧ OverflowSeen pre ∧ ScanExit e

private theorem region_or_scanned {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (seen : OverflowSeen h) : State h s ∨ Scanned h := by
  have reach := inv.reached
  induction reach generalizing w with
  | boot b loaded => exact (QuietPid1.overflowSeen_nil seen).elim
  | @snoc hist t d u es _ ran ih =>
    let e : Edge := ⟨t,d,u,es⟩
    obtain ⟨v, arch⟩ := inv.prefix hist.length e (by simp [e])
    have prior : Invariant installed hist t v := by simpa [e] using arch
    have oldSrc := src_prefix src (pre := hist) (e := e) (tail := []) rfl
    by_cases earlier : OverflowSeen hist
    · rcases ih prior oldSrc earlier with pos | ⟨pre, last, rest, split, old, exited⟩
      · obtain ⟨x, mem, overflow⟩ := earlier
        have noFork := ((List.pairwise_append.mp inv.deadlines).2.2 x mem e
          (by simp [e]) overflow).1
        rcases step prior oldSrc pos ran noFork with inside | exited
        · exact .inl inside
        · exact .inr ⟨hist,e,[],rfl,⟨x,mem,overflow⟩,exited⟩
      · exact .inr ⟨pre,last,rest ++ [e],by simp [split,e],old,exited⟩
    · have latest : DeadlineOverflow e := by
        apply Classical.byContradiction
        intro no
        exact earlier (QuietPid1.overflowSeen_init seen no)
      obtain ⟨c, time, call, who, nr, sample⟩ := latest
      obtain ⟨task, en, found, kind, pc⟩ := QuietPid1.clock_entry oldSrc.machine call who nr
      have here : Here t (Pid1Prov.savedIssueContext en) :=
        .inr ⟨task,en,found,kind.imp_right Or.inl,rfl⟩
      have pos := at_clock_issue prior oldSrc here pc
      have noFork : ∀ c', e.call = some c' → c'.nr ≠ 57 := by
        intro c' other
        obtain rfl := Option.some.inj (other.symm.trans call)
        omega
      rcases step prior oldSrc pos ran noFork with inside | ⟨⟨i, run⟩, _⟩
      · exact .inl inside
      · have notRun := QuietPid1.not_overflow_run run
        exact (notRun ⟨c,time,call,who,nr,sample⟩).elim

/-- Before PID 1 first enters any cleanup PC following overflow, its history
already contains a completed scan. This applies to both ways of entering gate_stop. -/
theorem scanned_before_cleanup {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (seen : OverflowSeen h) (selU : Control.selected u) (pc : u.RIP.toNat ∈ QuietPid1.CleanupPCs) :
    Scanned h := by
  rcases region_or_scanned inv src seen with inside | done
  · obtain ⟨p, mem, on⟩ := inside _ (here_capture sel)
    have bounds : ∀ p ∈ spans, 0x400000 ≤ p.lo ∧ p.hi < 0x407000 := by decide
    have gate := inv.endpoint.refined.machine.gateAt sel (Nat.le_trans (bounds p mem).1 on.1)
      (Nat.lt_of_le_of_lt on.2.1 (bounds p mem).2)
    rcases own_step inv src sel gate run ⟨p,mem,on⟩ _ (here_capture selU) with
      ⟨sp,listed,left,right,_⟩ | exit_
    · have apart : ∀ p ∈ spans, ∀ ip ∈ QuietPid1.CleanupPCs, ¬ (p.lo ≤ ip ∧ ip ≤ p.hi) := by decide
      exact (apart _ listed _ pc ⟨left,right⟩).elim
    · have apart : ∀ row ∈ scanEnds, row.2 ∉ QuietPid1.CleanupPCs := by decide
      exact (apart _ exit_ pc).elim
  · exact done

end ProvableZdr.Gate.Proof.Sub.MTruncate.OverflowScan
