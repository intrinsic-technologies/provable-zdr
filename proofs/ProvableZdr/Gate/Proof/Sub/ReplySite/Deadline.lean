import ProvableZdr.Gate.Proof.Sub.ReplySite.WaitingAtCopy
import ProvableZdr.Gate.Proof.Sub.ReplySite.Wake
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseWake
import ProvableZdr.Gate.Proof.Sub.GenModel.BlockedShown

namespace ProvableZdr.Gate.Proof.Sub.ReplySite
open Spec Spec.Gate LinuxUser LinuxUser.Machine Sub.Kept Sub.SealSite

/-- Recover the deadline for either the initial handler or the parked resume from the same
copy of the timespec. The retries preserve the waiting phase, and the stack row preserves the bytes. -/
theorem saved_deadline (phase : WaitingAtCopy) (bytes : ReplyDeadlineBytes) : SavedDeadline := by
  intro h s w entry inv owner held number
  have on := saved_sleep_span inv owner held number
  obtain ⟨task, found, saved⟩ := held
  have carries : Coverage.Carries task.phase entry := saved.imp_right Or.inl
  have here : Here s (Pid1Prov.savedIssueContext entry) := .inr ⟨task, entry, found, carries, rfl⟩
  have ret := (release_issue inv found carries on).1
  have ip : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x400349 := by
    change (entry.returnPoint.rip - 2).toNat = _
    rw [ret]; rfl
  obtain ⟨_, copy, _, _, inp, split, _, sel, pc, run, last, stackBytes⟩ :=
    stack_chain inv here ⟨sleepSpan, by simp [stackRow, sleepSpan], on⟩
  obtain ⟨pre, e, rest, _, i, hist, prior, selected, pc', run', retry, last', markers⟩ :=
    retry_from (fun inv => parts_of_inv inv) GenModel.blockedShownByResume
      h.length (Nat.le_refl _) inv _ here ip on.2.2
  have same : copy = e := last_unique (P := Own2f) (split.symm.trans hist)
    ⟨⟨inp, run⟩, sel, pc⟩ ⟨⟨i, run'⟩, selected, pc'⟩ last last'
  rw [same] at stackBytes
  have markS : enterSite s = none := by
    rcases saved with pending | ⟨_, blocked⟩ <;> simp_all [enterSite, Task.Phase.isUser]
  have markE : enterSite e.before = none := site_of_pc (show e.before.RIP.toNat = 0x400f2f by rw [pc']; rfl)
    (by decide +kernel)
  have copySite : siteAt pre e.before = .reply := by
    rw [hist] at owner
    simp only [siteAt, markS, markE, Option.getD_none, List.foldl_append, List.foldl_cons] at owner ⊢
    rwa [(privconst% ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseWake
      ProvableZdr.Gate.Proof.Sub.SealSite.fold_none) rest _ markers] at owner
  obtain ⟨k, ix, due, f, waiting⟩ := phase prior selected pc' copySite
  refine ⟨k, ix, due, f, ?_, timespec_shift (fun j hj => (stackBytes j hj).1) rfl rfl
    (bytes prior selected pc' copySite waiting)⟩
  rw [hist]
  apply retry_stretch _ waiting _ (hist ▸ inv.endpoint.monitor)
  intro y mem
  rcases List.mem_cons.mp mem with rfl | m
  · exact fun c hc who => absurd who (no_call_of_shown (Control.activeContext selected.1 selected.2) hc)
  · exact retry y m

end ProvableZdr.Gate.Proof.Sub.ReplySite
