import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentWrapper

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86Proofs CallSetup Pid1Entries Census Sub.Kept

/-- All direct callers of this wrapper, including reads outside the session protocol. -/
private def callers : List Nat := [0x4005ab, 0x4009e9, 0x400a4b, 0x400b79, 0x400ceb,
  0x4038d7, 0x403954, 0x405781]

/-- A direct CALL within the measured stack range cannot touch the scalar. -/
theorem call_scalar {h s w i u es dest} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (direct : gateCallLength s.RIP.toNat = some 5)
    (jump : relativeBranchAt s.RIP.toNat = some dest)
    (range : 8 ≤ (Sub.Pid1Stack.rspIn s.RIP.toNat).1 ∧ (Sub.Pid1Stack.rspIn s.RIP.toNat).2 ≤ 0x451040) :
    memory u pid1 0x451040 32 = memory s pid1 0x451040 32 := by
  obtain ⟨rlo,rhi⟩ := PhaseSrc.rsp_in src.extra.pid1Frames.2.1 sel
  have lo := Nat.le_trans range.1 rlo
  have hi := Nat.le_trans rhi range.2
  have sub : (s.regValue .rsp - 8).toNat = (s.regValue .rsp).toNat - 8 := by
    rw [BitVec.toNat_sub_of_le (show (8 : BitVec 64).toNat ≤ (s.regValue .rsp).toNat from lo)]
    rfl
  obtain ⟨_, _, _, _, _, _, ext, _⟩ :=
    Receive.direct_call_with_slot inv.endpoint.refined.machine sel direct jump run
  obtain ⟨b, size, old⟩ := scalar_bytes inv src
  have kept (k : Nat) : Control.gateByte u (0x451040 + k) = Control.gateByte s (0x451040 + k) := by
    refine WriteCensus.gateByte_of_applyByteStores inv.endpoint.refined.machine sel ext fun x mem eq => ?_
    obtain ⟨j, lt, pos⟩ := push_bytes mem
    have small : (s.regValue .rsp - 8).toNat + j < 2^64 := by rw [sub]; omega
    rw [add_toNat_of_lt small, sub] at pos
    omega
  have pos : 0 < b.size := by omega
  have anchor : (Control.gateByte u (0x451040+0)).isSome := by
    rw [kept 0, Contracts.Wire.gateByte_of_bytesAt old ⟨0,pos⟩]
    rfl
  have now := ReadParts.bytesAt_keep old ⟨_,anchor⟩ (fun j _ => kept j)
  simpa only [bytesAt,size] using now.trans old.symm

private theorem before_entry {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (on : Control.selected u) (target : u.RIP = 0x4000c0) : s.RIP.toNat ∈ callers := by
  set_option maxRecDepth 65536 in
  have sweep : All.allEntries.all (intoOk callers [0x4000c0]) = true := by decide +kernel
  set_option maxRecDepth 65536 in
  have calls : All.allEntries.all (callOk [0x4000c0]) = true := by decide +kernel
  rcases into_genS _ _ sweep calls (by decide +kernel) inv src sel run on (by rw [target]; decide) with
    hit | ⟨f,tail,head,rd,dest⟩
  · exact hit
  rcases readCall_continuation (head ▸ List.mem_cons_self) rd with ⟨_, pc⟩ | ⟨_, pc⟩
  all_goals rw [dest,pc] at target; contradiction

/-- The two protocol CALLs supply the read cursor. Every other caller of the
same syscall stub lies outside the read-frame site. -/
theorem read_entry {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (on : Control.selected u) (target : u.RIP = 0x4000c0) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  have fromPC := before_entry inv src sel run on target
  by_cases hd : s.RIP.toNat = ReleasePC.headerRead
  · exact read_call inv src hist sel run quiet true hd
  by_cases bd : s.RIP.toNat = ReleasePC.bodyRead
  · exact read_call inv src hist sel run quiet false bd
  have static := (show ∀ n ∈ callers, gateCallLength n = some 5 ∧ relativeBranchAt n = some 0x4000c0 ∧
    (8 ≤ (Sub.Pid1Stack.rspIn n).1 ∧ (Sub.Pid1Stack.rspIn n).2 ≤ 0x451040) ∧
    (n ∈ regionPCs → n = ReleasePC.headerRead ∨ n = ReleasePC.bodyRead) by decide +kernel) _ fromPC
  have owner := siteAt_snoc_none (h := h) (e := ⟨s,.run i,u,es⟩)
    (enterSite_none_of_quiet (show quietPC u.RIP.toNat = true by rw [target]; decide))
  apply at_wrapper inv hist on quiet (by rw [target]; decide)
  · intro _ atRead _
    have inside := (read_trace inv src).1.region (owner ▸ atRead) _ (Control.activeContext sel.1 sel.2)
    exact ((static.2.2.2 inside).elim hd bd).elim
  · intro _ _ atWrite; rw [target] at atWrite; exact absurd atWrite (by decide)
  · exact call_scalar inv src sel run static.1 static.2.1 static.2.2.1

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
