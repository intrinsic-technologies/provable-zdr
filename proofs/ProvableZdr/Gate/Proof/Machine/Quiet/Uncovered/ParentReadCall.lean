import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentReadReturn
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdLive
import ProvableZdr.Gate.Contracts.Wire.WrapperCut

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86Proofs CallSetup Pid1Entries Sub.Kept

/-- The return-address push from the main frame is below every byte of the
header, body, retained scalar and outgoing record. This also covers a zero-length buffer. -/
theorem bytes_after_main_call {h s w i u es dest} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (direct : gateCallLength s.RIP.toNat = some 5)
    (target : relativeBranchAt s.RIP.toNat = some dest)
    (rsp : s.regValue .rsp = 0x44bfa0) {a b} (above : 0x44bfa0 ≤ a)
    (old : bytesAt s a b) : bytesAt u a b := by
  obtain ⟨_, _, _, _, _, _, ext, _⟩ :=
    Receive.direct_call_with_slot inv.endpoint.refined.machine sel direct target step
  have bounds : ∀ j < 8, (s.regValue .rsp - 8 + BitVec.ofNat 64 j).toNat < 0x44bfa0 := by
    rw [rsp]; decide
  have kept (n : Nat) (lo : 0x44bfa0 ≤ n) : Control.gateByte u n = Control.gateByte s n := by
    refine WriteCensus.gateByte_of_applyByteStores inv.endpoint.refined.machine sel ext fun x mem eq => ?_
    obtain ⟨j, lt, at_⟩ := push_bytes mem
    have := bounds j lt
    omega
  obtain ⟨t, found, _⟩ := src.machine.pid1.pid1Process.task
  have anchor : (Control.gateByte u 0x451040).isSome = true := by
    rw [kept _ (by decide)]
    exact inv.endpoint.refined.machine.images.gateBssReadable found (by decide) (by decide)
  exact ReadParts.bytesAt_keep old ⟨_, anchor⟩ (fun j _ => kept _ (by omega))

theorem at_wrapper {h s w i u es} (inv : Invariant installed h s w) (hist : h ≠ [])
    (on : Control.selected u) (quiet : NoEmission h s (.run i) u es)
    (target : u.RIP.toNat ∈ ReleasePC.readWrapper ++ ReleasePC.writeWrapper)
    (read : ReadWrapperCut installed (h ++ [⟨s,.run i,u,es⟩]) u)
    (write : WriteWrapperCut installed (h ++ [⟨s,.run i,u,es⟩]) u w)
    (scalar : memory u pid1 0x451040 32 = memory s pid1 0x451040 32) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  have ⟨off, lo, unmarked⟩ := (show ∀ n ∈ ReleasePC.readWrapper ++ ReleasePC.writeWrapper,
    n ∉ Successor.callerWirePCs ∧ n < ReleasePC.recordScrub ∧ quietPC n = true by decide) _ target
  have owner := siteAt_snoc_none (h := h) (e := ⟨s,.run i,u,es⟩) (enterSite_none_of_quiet unmarked)
  exact (privconst% ProvableZdr.Gate.Proof.Successor ProvableZdr.Gate.Proof.Successor.wire_with_wrappers)
    (e := ⟨s,.run i,u,es⟩) (inv.endpoint.refined.wire hist) on read write off
    (fun ⟨low,_⟩ => (Nat.not_le_of_lt lo low).elim) (owner ▸ id) (by rw [quiet.2.2.2.2]) quiet.2.2.1 scalar

set_option maxHeartbeats 0 in
/-- Entering the shared read wrapper at either measured call keeps the actual
cursor bytes and records the precise issuing edge and stack base. -/
theorem read_call {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (header : Bool)
    (pc : s.RIP.toNat = if header then ReleasePC.headerRead else ReleasePC.bodyRead) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  have direct : gateCallLength s.RIP.toNat = some 5 := by rw [pc]; cases header <;> decide +kernel
  have target : relativeBranchAt s.RIP.toNat = some 0x4000c0 := by rw [pc]; cases header <;> decide +kernel
  have range : Sub.Pid1Stack.rspRange s.RIP.toNat = some (0x44bfa0, 0x44bfa0) := by
    rw [pc]; cases header <;> decide +kernel
  have bounds := (src.extra.pid1Frames.2.1.visible _ (Control.activeContext sel.1 sel.2)).1
    0x44bfa0 0x44bfa0 range
  have rsp : s.regValue .rsp = 0x44bfa0 := BitVec.eq_of_toNat_eq (Nat.le_antisymm bounds.2 bounds.1)
  obtain ⟨_, on, rip, _, _, regs, _, _⟩ :=
    Receive.direct_call_with_slot inv.endpoint.refined.machine sel direct target step
  have hit : s.RIP.toNat ∈ (if header then [ReleasePC.headerLoop, ReleasePC.headerRead] else
      [ReleasePC.bodyLoop, ReleasePC.bodyRead]) := by rw [pc]; cases header <;> decide
  obtain ⟨p, base, copied, ch, site, cur, live, baseAt, _, args⟩ :=
    (inv.endpoint.refined.wire hist).readLoop header sel hit
  have lo : 0x44bfa0 ≤ base := by rw [baseAt, rsp]; cases p <;> exact of_decide_eq_true rfl
  have read : ReadWrapperCut installed (h ++ [⟨s,.run i,u,es⟩]) u := by
    have at_ := pc.trans site.symm
    apply ReadWrapperCut.issued (e := ⟨s,.run i,u,es⟩) sel ⟨_,rfl⟩ at_ baseAt
      (show ReadCursor installed _ u p base copied from ⟨by simpa only [quiet.2.2.2.2] using cur.pending,
        cur.remaining, bytes_after_main_call inv src sel step direct target rsp lo cur.buffer,
        by simpa only [quiet.2.2.2.2] using cur.header⟩)
      (KfSigkill.ConfigFd.live_run (parts_of_src src) live step)
    obtain ⟨fd, ptr, len⟩ := args at_
    exact ⟨(congrArg (fun (v : BitVec 64) => (v.setWidth 32).toNat) (regs 7 (by decide))).trans fd,
      (congrArg BitVec.toNat (regs 6 (by decide))).trans ptr,
      (congrArg BitVec.toNat (regs 2 (by decide))).trans len⟩
  apply at_wrapper inv hist on quiet (by rw [rip]; decide) read
  · intro _ _ cut; rw [rip] at cut; exact absurd cut (by decide)
  · obtain ⟨b, size, old⟩ := scalar_bytes inv src
    have now := bytes_after_main_call inv src sel step direct target rsp (by decide) old
    simpa only [bytesAt, size] using now.trans old.symm

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
