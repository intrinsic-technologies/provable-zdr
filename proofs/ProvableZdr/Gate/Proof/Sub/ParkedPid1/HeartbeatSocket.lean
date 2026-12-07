import ProvableZdr.Gate.Proof.Sub.ParkedPid1.DescriptorAt
import ProvableZdr.Gate.Proof.Sub.Pid1Sites.InitialRecordAt

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup Census.Prov Boot

private def heartbeatCallerOk : Nat × Flow → Bool
  | (p, .call target _) => target != 0x400560 || p == 0x400ab7
  | _ => true

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem heartbeatCallers : successors.all heartbeatCallerOk = true := by decide +kernel

open Sub.Kept Sub.Pid1OpenSites.Launch in
open Sub.Pid1Stack (callPC) in
private theorem heartbeatBootSite {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x40057f) : siteAt h s = .boot := by
  have parts := parts_of_inv inv
  have past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before := past_of_inv inv
  have reached : ReleasePC.reached s.RIP.toNat = true := by rw [pc]; decide +kernel
  have at_ := (fnTop_of_parts inv parts past).selected sel reached
  rw [pc, show fnOf 0x40057f = 0x400560 by decide] at at_
  cases stack : callStack h with
  | nil => simp [stack, FnAt, rootFns] at at_
  | cons f tail =>
    have target : Sub.Kept.callTarget (callPC f) = some 0x400560 := by
      simpa [stack, FnAt] using at_
    obtain ⟨k, flow⟩ := ReqArm.callTarget_mem target
    have caller : callPC f = 0x400ab7 := by
      simpa [heartbeatCallerOk] using List.all_eq_true.mp heartbeatCallers _ flow
    have frame : f ∈ callStack h := stack ▸ List.mem_cons_self
    have bootFrame := (OpenSite.oinv_of_inv parts_of_inv inv).bootFrame f frame
      (by rw [caller]; decide)
    exact OpenSite.stay_src bootFrame sel (by rw [pc]; decide)

private theorem heartbeatRow_of_bootRow {h s}
    (pc : (ThreadContext.capture s).RIP.toNat = 0x40057f)
    (row : bootRow h s .running (ThreadContext.capture s)) :
    heartbeatRow h s (ThreadContext.capture s) := by
  rcases bootRow_chain row with chain | chain | (chain | chain | chain) | chain | chain
  · simp [bootRow, entryRow, chain, pc] at row
  · simp [bootRow, mainRow, chain, pc] at row
  · simp [bootRow, connectRow, chain, pc] at row
  · simp [bootRow, connectRow, chain, pc] at row
  · simpa only [bootRow, chain] using row
  · simp only [markerChains, List.mem_cons, List.not_mem_nil, or_false] at chain
    rcases chain with c | c | c | c | c | c <;>
      simp [bootRow, wrapperRow, c, pc] at row
  · simp only [socketChains, List.mem_cons, List.not_mem_nil, or_false] at chain
    rcases chain with c | c | c | c | c | c | c <;>
      simp [bootRow, wrapperRow, c, pc] at row

/-- The heartbeat call uses the socket recorded by the connected boot row. -/
theorem heartbeatSocket : HeartbeatSocket := by
  intro h s w inv sel pc
  have row := (Sub.Pid1Sites.bootLedger_of_inv inv (heartbeatBootSite inv sel pc)).rows.1 sel
  have atCall := heartbeatRow_of_bootRow pc row
  have connected : HeartbeatAt .connected h s (s.regValue .rbx).toNat := by
    change (ThreadContext.capture s).RIP.toNat = _ at pc
    simp [heartbeatRow, pc] at atCall
    exact atCall.1
  obtain ⟨id, stage, sock, peer⟩ := connected
  simp only [SockFd, Option.bind_eq_some_iff] at sock
  obtain ⟨f, file, sid⟩ := sock
  have small : (s.regValue .rbx).toNat < 8 := by
    refine Nat.lt_of_not_le fun large => ?_
    have none := inv.sourceFacts.machine.fds.1.2.2.2.2.2.2.2.2 _ large
    rw [none] at file
    cases file
  have target : PeerFd s (s.regValue .rbx).toNat := peer.1
  refine ⟨by rw [stage.1]; rfl, id, f, ?_, sid, target.1 f file⟩
  rwa [Nat.mod_eq_of_lt (by omega : (s.regValue .rbx).toNat < 2^32)]

end ProvableZdr.Gate.Proof.Sub.ParkedPid1
