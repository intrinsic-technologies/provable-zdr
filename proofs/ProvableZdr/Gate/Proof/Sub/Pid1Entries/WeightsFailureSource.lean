import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsBranchResults

namespace ProvableZdr.Gate.Proof.Pid1Entries.Weights
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Census
open Sub.Kept

set_option maxRecDepth 100000

def OpenRejected : Prop := ∀ {h s w}, Invariant installed h s w → Control.selected s →
  s.RIP = 0x4013f8 → chain <+: callSites h → (monAt installed h).session.phase = .sending fail .paused

def HeaderRejected : Prop := ∀ {h s w}, Invariant installed h s w → Control.selected s →
  s.RIP = 0x4031c5 → chain <+: callSites h → condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = true →
  (monAt installed h).session.phase = .sending fail .paused

/-- A WEIGHTS switch with index two can only enter its own handler. -/
private theorem switchTarget {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pos : onSpan h (ThreadContext.capture s) (.at 0x4011c0 chain))
    (step : Engine.step P s (.run i) = .next u es) : Control.selected u ∧ u.RIP = 0x40133a := by
  have ip : s.RIP = 0x4011c0 := BitVec.eq_of_toNat_eq (rip_of_on pos).1
  have reg : s.regValue .rax = 2 := by
    rcases weightsRegion inv (here_capture sel) pos (by decide +kernel) (by decide) with tag | mem
    · simp only [Sub.WeightsArm.PTag, Sub.WeightsArm.capture_rip, Sub.WeightsArm.capture_get, ip] at tag
      rcases tag with ⟨bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ | ⟨_,val⟩
      all_goals first | exact val | exact absurd bad (by decide)
    · exact absurd mem (by decide)
  obtain ⟨_, active, dest, _⟩ := (privconst% ProvableZdr.Gate.Contracts.Receive.WeightsControl
    ProvableZdr.Gate.Proof.Receive.weights_indirect_step) inv sel ip reg step
  exact ⟨active, dest⟩

/-- Inspect every measured predecessor of the common failure epilogue under the WEIGHTS caller. -/
theorem failureSource (entry : Receive.WeightsEntry) (auth : OpenRejected) (hdr : HeaderRejected)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x4057dd)
    (caller : chain <+: callSites h) : (monAt installed h).session.phase = .sending fail .paused := by
  have on : ∃ p ∈ failureSources.live, onSpan h (ThreadContext.capture s) p :=
    ⟨_, List.mem_singleton_self _, by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide, caller⟩
  obtain ⟨h0, e, _, tail, i, split, src, dec, active, anch, _, _, stay, _⟩ :=
    Row.holds_regs failureSources failureSources_closed (by simp [failureSources]) rfl
      (deadRows _ (by decide +kernel)) inv _ (here_capture sel) on
  rcases anch with ⟨_, p, mem, pos⟩ | ⟨_, bad, _⟩
  · rw [split]
    apply Sub.SealSite.quiet_stretch _ _ (since_quiet (r := failureSources) (by decide +kernel) (split ▸ inv) dec stay)
    simp only [failureSources, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have run := Phase.anchor_step inv split dec
      obtain ⟨selU, dest⟩ := switchTarget src active pos run
      obtain ⟨_, p, mem, pos⟩ := after_anchor_on inv (here_capture sel) on split stay selU (by rw [dest]; decide)
      exact (not_on_of_all (pc := 0x40133a) (L := failureSources.live ++ failureSources.anchors) (by decide)
        (congrArg BitVec.toNat dest) ⟨p, mem, pos⟩).elim
    all_goals have n : e.before.RIP.toNat = _ := (rip_of_on pos).1
    all_goals have site := weighedSite src active (by decide : 0x400dbe ∈ chain) pos.2.2 (by rw [n]; decide)
    · have ip' : e.before.RIP = 0x401367 := BitVec.eq_of_toNat_eq n
      obtain ⟨st, dest⟩ := jump_taken inv (here_capture sel) on split stay F4011a0P00.step401367 src active ip' dec (by decide) (by decide)
      obtain ⟨_, _, _, dir⟩ := Sub.MTruncate.jcc32_exec (p := 0x401367) (cc := 2) (d := 0x4470)
        (T := 0x4057dd) (F := 0x40136d) src.endpoint.refined.machine active ip' (by decide) (by decide)
        (by decide) (by decide +kernel) (by decide) (by decide) st
      rw [(guards entry src active site).length ip', dest] at dir
      exact absurd dir (by decide)
    · exact auth src active (BitVec.eq_of_toNat_eq n) pos.2.2
    · have ip' : e.before.RIP = 0x4031c5 := BitVec.eq_of_toNat_eq n
      obtain ⟨st, dest⟩ := jump_taken inv (here_capture sel) on split stay F4011a0P08.step4031c5 src active ip' dec (by decide) (by decide)
      obtain ⟨_, _, _, dir⟩ := Sub.MTruncate.jcc32_exec (p := 0x4031c5) (cc := 5) (d := 0x2612)
        (T := 0x4057dd) (F := 0x4031cb) src.endpoint.refined.machine active ip' (by decide) (by decide)
        (by decide) (by decide +kernel) (by decide) (by decide) st
      apply hdr src active ip' pos.2.2
      cases fl : condHolds 5 (StatusFlags.ofRFLAGS e.before.RFLAGS) with
      | false => rw [fl, dest] at dir; exact absurd dir (by decide)
      | true => rfl
    · have ip' : e.before.RIP = 0x4031f7 := BitVec.eq_of_toNat_eq n
      obtain ⟨st, dest⟩ := jump_taken inv (here_capture sel) on split stay F4011a0P08.step4031f7 src active ip' dec (by decide) (by decide)
      obtain ⟨_, _, _, dir⟩ := Sub.MTruncate.jcc32_exec (p := 0x4031f7) (cc := 14) (d := 0x25e0)
        (T := 0x4057dd) (F := 0x4031fd) src.endpoint.refined.machine active ip' (by decide) (by decide)
        (by decide) (by decide +kernel) (by decide) (by decide) st
      apply writeFailure entry src active ip' pos.2.2
      cases fl : condHolds 14 (StatusFlags.ofRFLAGS e.before.RFLAGS) with
      | false => rw [fl, dest] at dir; exact absurd dir (by decide)
      | true => rfl
    · have ip' : e.before.RIP = 0x403200 := BitVec.eq_of_toNat_eq n
      obtain ⟨st, dest⟩ := jump_taken inv (here_capture sel) on split stay F4011a0P08.step403200 src active ip' dec (by decide) (by decide)
      obtain ⟨_, _, _, dir⟩ := Sub.MTruncate.jcc32_exec (p := 0x403200) (cc := 2) (d := 0x25d7)
        (T := 0x4057dd) (F := 0x403206) src.endpoint.refined.machine active ip' (by decide) (by decide)
        (by decide) (by decide +kernel) (by decide) (by decide) st
      rw [(guards entry src active site).count ip', dest] at dir
      exact absurd dir (by decide)
    · have ip' : e.before.RIP = 0x4032b5 := BitVec.eq_of_toNat_eq n
      obtain ⟨st, dest⟩ := jump_taken inv (here_capture sel) on split stay F4011a0P08.step4032b5 src active ip' dec (by decide) (by decide)
      obtain ⟨_, _, _, dir⟩ := Sub.MTruncate.jcc32_exec (p := 0x4032b5) (cc := 8) (d := 0x2522)
        (T := 0x4057dd) (F := 0x4032bb) src.endpoint.refined.machine active ip' (by decide) (by decide)
        (by decide) (by decide +kernel) (by decide) (by decide) st
      rw [closeOK entry src active ip' pos.2.2, dest] at dir
      exact absurd dir (by decide)
  · simp [failureSources] at bad

end ProvableZdr.Gate.Proof.Pid1Entries.Weights
