import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SrcPremises
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.Path

import ProvableZdr.Gate.Proof.Sub.SealSite.ChildMarkerRetry

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser Extra.ChildTrack Sub.ChildExecPath Sub.ExecIsolation Sub.SealSite.ChildGate

/-- Processor readiness through entry to the reporter and its subsequent steps. -/
private theorem reporter {h s w tid pre f tail p j}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (other : tid ≠ pid1)
    (cut : h = pre ++ f :: tail) (birth : Birth pre f tid p)
    (alive : ∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid)
    (walk : Walk rules tid p f.after tail (.reporter j) s) (inside : ¬ Outside s tid) : ChildProcessor s tid := by
  obtain ⟨⟨_,prior⟩,origin⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut
  have small := (birth.statusFd_bounds prior origin.machine (CallSetup.last_segment (cut ▸ inv.reached)).1).2
  have sourceAt {xs e rest} (split : tail = xs ++ e :: rest) :
      ∃ w, Invariant installed ((pre ++ [f]) ++ xs) e.before w ∧ SourceFacts ((pre ++ [f]) ++ xs) e.before ∧
        outstandingChild ((pre ++ [f]) ++ xs) = some tid ∧ ∃ v, Invariant installed (((pre ++ [f]) ++ xs) ++ [e]) e.after v := by
    have at_ : h = ((pre ++ [f]) ++ xs) ++ e :: rest := by simp [cut,split]
    obtain ⟨⟨w,before⟩,facts⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src at_
    exact ⟨w,before,facts,by simpa [split] using alive xs.length (by simp [split]),Contracts.Reply.after_edge inv at_⟩
  have result := (privconst% ProvableZdr.Gate.Proof.Sub.SealSite.ChildReporterArchive ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate.archived) (base := pre ++ [f]) walk (fun split => sourceAt split) (by
    intro xs e rest k split prev
    obtain ⟨_,before,facts,_,_⟩ := sourceAt split
    apply SetupFrame.along_uninterrupted_of_exec before facts other forkSpill forkEngine CompleteNoGrowthProof.execNoGrowth outsideKept (by simp) birth _ prev
    intro n le
    have held := alive n (by simp [split]; omega)
    simpa only [split,List.take_append_of_le_length le] using held) other small CompleteNoGrowthProof.execNoGrowth outsideKept markerRetry
  rcases result with outside | state
  · exact (inside outside).elim
  · exact state.2.1.1.cpu

theorem liveProcessorInside {h s w tid pre f tail p ph}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (other : tid ≠ pid1)
    (cut : h = pre ++ f :: tail) (birth : Birth pre f tid p)
    (alive : ∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid)
    (walk : Walk rules tid p f.after tail ph s) (tag : Sub.ChildAssembly.PreEngine ph) (inside : ¬ Outside s tid) :
    ChildProcessor s tid := by
  cases ph with
  | setup j =>
    rcases SetupFrame.along_of_exec inv src other forkSpill forkEngine
        CompleteNoGrowthProof.execNoGrowth outsideKept cut birth alive walk with outside | frame
    · exact (inside outside).elim
    · exact frame.path.cpu
  | reporter j => exact reporter inv src other cut birth alive walk inside
  | _ => cases tag

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
