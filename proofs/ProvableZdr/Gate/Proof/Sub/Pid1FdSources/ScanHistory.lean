import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ScanCoverage
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ScanArrival
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ScanRequestRows
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ScanStopRows
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ScanOverflowRows

/-! # Register and cleared-word patterns throughout PID 1's descriptor scans -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Scan.Program
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 CallSetup Census Census.Prov Sub.Kept
open Pid1Entries (intoOk)
open Sub.Kept.PhaseLoops (callBack)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem executes {a : Nat} (mem : a ∈ sources) : Executes a := by
  have all : sources.all (fun a => requestPCs.contains a || stopPCs.contains a || overflowPCs.contains a) = true := by decide +kernel
  have row := List.all_eq_true.mp all _ mem
  simp only [Bool.or_eq_true,List.contains_iff_mem] at row
  rcases row with (r | r) | r
  · intro h s w i u es; exact request_executes r
  · intro h s w i u es; exact stop_executes r
  · intro h s w i u es; exact overflow_executes r

theorem at_rows (bss : BssFdStepSrc) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) : At nodes PatternAt s := by
  apply walk bss nodes sources PatternAt _ sweep (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) _ inv src
  · intro a mem h s w i u es g inv src past current on step after pc inside _
    apply selected_step bss inv src on step after pc mem inside (executes mem)
    by_cases here : a ∈ nodes
    · have insideS : (ThreadContext.capture s).RIP.toNat ∈ nodes := pc ▸ here
      have old := current _ (Control.activeContext on.1 on.2) insideS insideS
      change HasPattern (patterns s.RIP.toNat) _ _ at old
      rwa [pc] at old
    · by_cases entry : a ∈ entries
      · exact initial inv src on pc entry
      · have coverage : sources.all (fun a => nodes.contains a || entries.contains a ||
            [Loop.request,.stop,.overflow].any (fun l => a == l.caller+5)) = true := by decide +kernel
        have row := List.all_eq_true.mp coverage _ mem
        simp only [Bool.or_eq_true,List.contains_iff_mem,here,entry,false_or,List.any_eq_true] at row
        obtain ⟨l,_,found⟩ := row
        obtain rfl := beq_iff_eq.mp found
        exact returned l bss inv src on pc past
  · intro ctx s u same old inside
    obtain ⟨p,member,clears,values⟩ := old inside
    exact ⟨p,member,clears.keep (small inside member) same,values⟩

theorem selected_pattern (bss : BssFdStepSrc) {h s w a} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP.toNat = a) (inside : a ∈ nodes) :
    HasPattern (patterns a) (ThreadContext.capture s) s := by
  have mem : (ThreadContext.capture s).RIP.toNat ∈ nodes := pc ▸ inside
  have old := at_rows bss inv src _ (Control.activeContext on.1 on.2) mem mem
  change HasPattern (patterns s.RIP.toNat) _ _ at old
  rwa [pc] at old

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Scan.Program
