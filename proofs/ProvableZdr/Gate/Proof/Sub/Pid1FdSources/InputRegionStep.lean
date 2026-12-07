import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.InputRegionRun

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.InputPath
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs CallSetup Census Census.Prov Sub.Kept

/-- A selected PID-1 instruction crossed one of the measured region boundaries. -/
def Exit (e : Edge) : Prop :=
  (∃ i, e.decision = .run i) ∧ Control.selected e.before ∧ Control.selected e.after ∧
    (e.before.RIP.toNat, e.after.RIP.toNat) ∈ exits

private theorem keep_position {h g ctx} (same : callSites g = callSites h)
    (old : Position h ctx) : Position g ctx := by
  obtain ⟨p, mem, lo, hi, stack⟩ := old
  exact ⟨p, mem, lo, hi, same ▸ stack⟩

private theorem bounds_checked : spans.all (fun p => decide (0x400000 ≤ p.lo ∧ p.hi < 0x407000)) = true := by decide +kernel

private theorem syscall_off : syscallPCs.all (fun p => !exits.contains (p.toNat,p.toNat)) = true := by decide +kernel

/-- Every edge stays inside the input preparation region or executes one of its measured exits. -/
theorem step {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (old : State h s) (ran : Engine.step P s d = .next u es) :
    State (h ++ [⟨s,d,u,es⟩]) u ∨ Exit ⟨s,d,u,es⟩ := by
  by_cases exit_ : Exit ⟨s,d,u,es⟩
  · exact .inr exit_
  left
  intro ctx here
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    obtain ⟨p, mem, on⟩ := old _ (here_capture active)
    have bounds : ∀ p ∈ spans, 0x400000 ≤ p.lo ∧ p.hi < 0x407000 :=
      fun p m => of_decide_eq_true (List.all_eq_true.mp bounds_checked _ m)
    have gate := inv.endpoint.refined.machine.gateAt active (Nat.le_trans (bounds p mem).1 on.1)
      (Nat.lt_of_le_of_lt on.2.1 (bounds p mem).2)
    rcases own_step inv src active gate ran ⟨p, mem, on⟩ ctx here with inside | edge
    · exact inside
    · exfalso
      rcases pid1_run_row_or_syscall inv active ran with row | ⟨t, en, found, ph, issued⟩
      · have sel : Control.selected u := ⟨row.current.trans active.1, row.task ▸ active.2⟩
        obtain rfl := here_selected sel here
        exact exit_ ⟨⟨i, rfl⟩, active, sel, edge⟩
      · obtain rfl := Here.unique here (.inr ⟨t, en, found, .inl ph, rfl⟩)
        have saved : (Pid1Prov.savedIssueContext en).RIP = s.RIP := by
          change en.returnPoint.rip - 2 = s.RIP
          rw [issued.ret]; exact BitVec.add_sub_cancel _ _
        rw [saved] at edge
        have sys : s.RIP ∈ syscallPCs := issued.site
        have off := List.all_eq_true.mp syscall_off _ sys
        simp at off
        exact off edge
  · obtain ⟨frame, keep⟩ := nonPid1Frame_step Pid1Stack.handlers inv src.machine ran
      (fun i dec sel => own ⟨i, dec, sel⟩)
    have sites : callSites (h ++ [⟨s,d,u,es⟩]) = callSites h := by
      apply callSites_of; rw [callStack_snoc, keep]; rfl
    rcases here with shown | ⟨t, entry, found, carries, rfl⟩
    · rcases frame.visible ctx shown with prev | ⟨t, entry, v, was, carries, rfl⟩
      · exact keep_position sites (old _ (.inl prev))
      · obtain ⟨p, mem, on⟩ := old _ (.inr ⟨t, entry, was, carries, rfl⟩)
        obtain ⟨pc, rip, regs, _⟩ := Pid1Stack.measured_of_carries src.machine was carries
        have saved : (Pid1Prov.savedIssueContext entry).RIP = pc := by
          change entry.returnPoint.rip - 2 = pc
          rw [rip]; exact BitVec.add_sub_cancel _ _
        obtain ⟨_, small, _⟩ := syscall_fn regs.row
        have back : (entry.complete v).RIP.toNat = pc.toNat + 2 := by
          rw [Census.syscallComplete_rip, rip]
          exact Pid1Stack.add_toNat (pc := pc) (n := 2) (by omega)
        have chk := checked_at mem (saved ▸ has_of_on on) (sys_row regs.row)
        apply covers_sound (k := p.chain)
        · rw [back]; exact chk
        · rw [sites]; exact on.2.2
    · obtain ⟨prev, was, held⟩ := frame.carries t entry found carries
      exact keep_position sites (old _ (.inr ⟨prev, entry, was, held, rfl⟩))

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.InputPath
