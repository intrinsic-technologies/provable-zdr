import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentTransferSite
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentReadyArms
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentReadEntry
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentWriteCall

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86Proofs CallSetup Pid1Entries Census Sub.Kept

private def otherWrites : List Nat := [0x40057f,0x4031e9,0x403379,0x405dcd]

private theorem data_nonwrite {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (isPipe : Bool) (pc : s.RIP.toNat = Transfer.transferPC isPipe) :
    ¬(siteAt h s).writes := by
  rcases Transfer.chain_at inv src sel isPipe pc with ⟨k,under⟩ | ready
  · exact Transfer.nonready inv src sel isPipe k pc under
  · exfalso
    apply Ready.arms_never inv src (.inl (Control.activeContext sel.1 sel.2))
    exact ⟨⟨0x402bdf,0x40443f,Ready.chain⟩,by decide,
      by change 0x402bdf ≤ s.RIP.toNat; rw [pc]; cases isPipe <;> decide,
      by change s.RIP.toNat ≤ 0x40443f; rw [pc]; cases isPipe <;> decide,ready⟩

set_option maxRecDepth 65536 in
private theorem write_incoming : All.allEntries.all (intoOk (otherWrites ++ ReleasePC.frameWrites) [0x400160]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem write_targets : All.allEntries.all (callOk [0x400160]) = true := by decide +kernel

/-- A CALL reaches the write wrapper either with a prepared protocol frame or under a non-writing site. -/
theorem write_entry {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (hist : h ≠ []) (sel : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (quiet : NoEmission h s (.run i) u es) (on : Control.selected u) (target : u.RIP = 0x400160) :
    WireRefinement installed (h ++ [⟨s,.run i,u,es⟩]) u w := by
  have sourcePC := gate_sources _ _ write_incoming write_targets (by decide +kernel) (by decide)
    inv src sel run on (by rw [target]; decide)
  rcases List.mem_append.mp sourcePC with other | frame
  · have nonwrite : ¬(siteAt h s).writes := by
      simp only [otherWrites,List.mem_cons,List.not_mem_nil,or_false] at other
      rcases other with boot | weights | pipe | child
      · rw [heartbeat_site inv src sel boot]; simp [Site.writes]
      · exact data_nonwrite inv src sel false weights
      · exact data_nonwrite inv src sel true pipe
      · exact (ModelFile.not_child_status inv src sel child).elim
    have static := (show ∀ n ∈ otherWrites, gateCallLength n = some 5 ∧ relativeBranchAt n = some 0x400160 ∧
      8 ≤ (Sub.Pid1Stack.rspIn n).1 ∧ (Sub.Pid1Stack.rspIn n).2 ≤ 0x451040 by decide +kernel) _ other
    have site := siteAt_snoc_none (h := h) (e := ⟨s,.run i,u,es⟩)
      (enterSite_none_of_quiet (show quietPC u.RIP.toNat = true by rw [target]; decide))
    apply at_wrapper inv hist on quiet (by rw [target]; decide)
    · intro _ _ read; rw [target] at read; exact absurd read (by decide)
    · intro _ active _; exact (nonwrite (site ▸ active)).elim
    · exact call_scalar inv src sel run static.1 static.2.1 static.2.2
  · exact write_call inv src hist sel run quiet frame

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
