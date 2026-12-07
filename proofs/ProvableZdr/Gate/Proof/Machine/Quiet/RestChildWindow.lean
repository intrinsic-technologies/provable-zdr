import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkSlotLive
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.LiveSlot
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotSource
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLooseFinalSrc
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs Sub.ChildReadEnds Sub.MTruncate
open X86 X86Proofs

private theorem span_window {h ctx} (pos : ForkWaitPosition h ctx) : ChildWindow ctx.RIP.toNat := by
  obtain ⟨p, mem, lo, hi, _⟩ := pos
  have table : ∀ p ∈ forkWaitSpans, (List.range (p.hi - p.lo + 1)).all
      (fun j => decide (ChildWindow (p.lo + j))) = true := by decide +kernel
  have ok := of_decide_eq_true (List.all_eq_true.mp (table p mem) (ctx.RIP.toNat - p.lo)
    (List.mem_range.mpr (by omega)))
  simpa only [Nat.add_sub_of_le lo] using ok

/-- Before a failed wait, in the measured fork/wait region the parent's
two early fork branches test the positive PID. Every other exit from the
fork/wait rows stays inside the child window. -/
theorem window_run_of_region {h s w tid i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (tracked : Live h tid) (region : ForkWaitState h s)
    (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (after : Control.selected u) : ChildWindow u.RIP.toNat := by
  rcases forkWait_step inv src region step (Sub.Kept.here_capture after) with pos | ⟨pc, exit_, own | ret⟩
  · exact span_window pos
  · obtain ⟨_, _, _, from_, _, _⟩ := own
    change (pc, u.RIP.toNat) ∈ forkWaitExits at exit_
    have slot := slot_of_source (Sub.Kept.SlotLoose.childSlotStep_of_spill_src Pid1Prov.outputSpill) inv src
    have ctx := slot.ctx tid tracked _ (Control.activeContext sel.1 sel.2)
    simp only [forkWaitExits, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at exit_
    rcases exit_ with ⟨rfl, dst⟩ | ⟨rfl, dst⟩ | ⟨_, dst⟩ | ⟨_, dst⟩
    · have ip : s.RIP = 0x4037ad := BitVec.eq_of_toNat_eq from_
      have flags := (win_at (p := 0x4037ad) from_ ctx rfl rfl).tested rfl
      have sf : (StatusFlags.ofRFLAGS s.RFLAGS).SF = false := flags.1
      obtain ⟨_, _, _, rip⟩ := jcc32_exec (cc := 8) (d := 0x2ae) (T := 0x403a61) (F := 0x4037b3)
        inv.endpoint.refined.machine sel ip (by decide) (by decide) (by decide) (by decide +kernel)
        (by decide) (by decide) step
      rw [condHolds_8, sf] at rip
      rw [rip]
      decide
    · have ip : s.RIP = 0x4037b3 := BitVec.eq_of_toNat_eq from_
      have zf : (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false :=
        (win_at (p := 0x4037b3) from_ ctx rfl rfl).signed rfl
      obtain ⟨_, rip⟩ := Cleanup.fork_zero_run inv sel ip step
      rw [zf] at rip
      rw [rip]
      decide
    all_goals rw [dst]; decide
  · obtain ⟨_, t, en, row, carried, _⟩ := ret
    have user := sel.2
    rcases carried with ph | ⟨_, ph⟩ | ⟨_, ph⟩ <;> simp [row, ph, Task.Phase.isUser] at user

/-- A physically present child supplies the measured fork/wait region. -/
theorem window_live_run {h s w tid t i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (tracked : Live h tid) (found : s.external.task? tid = some t)
    (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (after : Control.selected u) : ChildWindow u.RIP.toNat := by
  exact window_run_of_region inv src tracked (ForkSlot.region inv src tracked.1 found) sel step after

/-- A task still in the kernel table cannot have had an earlier failed wait
on this PID: the wait removes it and the terminal monitor forbids another fork. -/
theorem window_task_run {h s w tid t i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (tracked : outstandingChild h = some tid)
    (found : s.external.task? tid = some t) (sel : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (after : Control.selected u) :
    ChildWindow u.RIP.toNat :=
  window_live_run inv src (slotLive_of_task inv src tracked found) found sel step after

end ProvableZdr.Gate.Proof.QuietRest
