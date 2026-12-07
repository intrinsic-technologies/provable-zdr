import ProvableZdr.Gate.Contracts.Reply.LoadKey
import ProvableZdr.Gate.Proof.Sub.Kept.ReplyOrigin
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Supply
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseRows
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadPhase
import ProvableZdr.Gate.Proof.Sub.Port.AttestDrawSite

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Sub.Kept

/-- The CBOR string encoder and its calls to the header encoder and memcpy. -/
private def encoderSpans (start last header copy : Nat) (call : Nat) : List Span :=
  [⟨start, last, [call]⟩, ⟨0x406410, 0x406516, [header, call]⟩,
    ⟨0x4067f0, 0x40681e, [copy, call]⟩]

/-- The path from the attest draw loop through the document request encoder to the ioctl. -/
private def ioctlRow : Row where
  anchors := [.at 0x401db1]
  live := [⟨0x4000e0, 0x4000f6, []⟩, ⟨0x402d20, 0x402efc, []⟩,
    ⟨0x4067f0, 0x40681e, [0x402d35]⟩, ⟨0x4066d0, 0x406714, [0x402d90]⟩] ++
    [0x402df9, 0x402e47, 0x402e89].flatMap (encoderSpans 0x4063b0 0x406407 0x4063c6 0x4063f0) ++
    [0x402e68, 0x402eab].flatMap (encoderSpans 0x406520 0x406577 0x406536 0x406560)

private theorem ioctl_closed : ioctlRow.closed = true := by decide +kernel

private theorem fold_unmarked {xs : List Edge} (quiet : ∀ x ∈ xs, enterSite x.before = none) (init : Site) :
    xs.foldl (fun site e => (enterSite e.before).getD site) init = init := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simpa only [List.foldl_cons, quiet x List.mem_cons_self, Option.getD_none] using
      ih (fun y mem => quiet y (List.mem_cons_of_mem _ mem))

/-- Every observed NSM response comes from an ioctl at the ATTEST site. Between
the attest draw loop and its ioctl, no selected instruction enters another site. -/
theorem attestRequestSite : Contracts.Reply.AttestRequestSite := by
  intro h w e inv _ observed
  obtain ⟨_, _, _, _, c, _, _, seen, parent, ioctl, _⟩ := Contracts.Reply.nsm_reply_facts observed
  obtain ⟨task, entry, found, carries, number⟩ := Pid1Entries.carried_of_call seen parent
  have row := Pid1Entries.Phase.saved_row (parts_of_inv inv).machine found carries
  have numbers : Coverage.syscallRows.all (fun r => r.2 != 16 || r.1 == 0x4000f6) = true := by
    decide +kernel
  have nr := number.symm.trans ioctl
  have ip : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x4000f6 := by
    simpa [nr] using List.all_eq_true.mp numbers _ row
  have here : Here e.before (Pid1Prov.savedIssueContext entry) := .inr ⟨task, entry, found, carries, rfl⟩
  have since := Row.holds_regs ioctlRow ioctl_closed (by simp [ioctlRow]) rfl (by simp [ioctlRow]) inv
    _ here ⟨⟨0x4000e0, 0x4000f6, []⟩, by decide, by simp [onSpan, ip]⟩
  obtain ⟨pre, a, _, rest, _, split, atA, _, selected, anchored, _, _, stay, _⟩ := since
  have anchor : a.before.RIP.toNat = 0x401db1 := by
    rcases anchored with ⟨_, p, member, lo, hi, _⟩ | ⟨p, member, _⟩
    · obtain rfl := List.mem_singleton.mp member
      change 0x401db1 ≤ a.before.RIP.toNat at lo
      change a.before.RIP.toNat ≤ 0x401db1 at hi
      omega
    · simp [ioctlRow] at member
  have stack := Pid1Entries.mainStackPremises
  have draw := AttestDrawSite.drawSiteInv_of_inv
    ⟨Pid1Phase.handler_kept, Pid1Phase.exit_kept, Pid1Phase.exec_kept,
      Pid1Phase.start_kept, Pid1Phase.resume_kept⟩ stack.machine stack.coverage stack.visibleKept
      stack.liveFrames stack.retAligned atA
  have first := (draw.ctxOk _ (Control.activeContext selected.1 selected.2)).1 (Or.inl (by
    change decide (0x4013fd ≤ a.before.RIP.toNat ∧ a.before.RIP.toNat < 0x401dc5) = true
    rw [anchor]; decide))
  have quiet (x : Edge) (mem : x ∈ rest) : enterSite x.before = none := by
    apply Classical.byContradiction
    intro marked
    obtain ⟨on, site⟩ := enterSite_some marked
    obtain ⟨left, right, eq⟩ := List.append_of_mem mem
    obtain ⟨span, hs, lo, hi, _⟩ := stay left x right eq _ (here_capture on)
      (List.all_eq_true.mp sitePCs_reached _ site)
    have apart : (ioctlRow.live ++ ioctlRow.anchors).all
        (fun p => sitePCs.all (fun pc => !p.has pc)) = true := by decide +kernel
    have miss := List.all_eq_true.mp (List.all_eq_true.mp apart span hs) _ site
    change span.lo ≤ x.before.RIP.toNat at lo
    change x.before.RIP.toNat ≤ span.hi at hi
    simp [Span.has, lo, hi] at miss
  have off : enterSite e.before = none := by
    apply Classical.byContradiction
    intro mark
    exact Sub.Pid1Stack.noCarries_of_selected (enterSite_some mark).1 found carries
  simpa only [siteAt, off, split, Option.getD_none, List.foldl_append, List.foldl_cons, fold_unmarked quiet]
    using first

end ProvableZdr.Gate.Proof.Sub.SealSite
