import ProvableZdr.Gate.Proof.Machine.Extra.IoFormationSource
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildMarkerRetry
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkPending

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra ChildTrack ChildExecPath SealSite.ChildGate CallSetup

/-- Recover the reporter's saved operands and private pages at a pending entry from the
same fork. The archived induction includes the kernel transitions made while it is parked. -/
theorem reporterState_of_walk {h s w tid pre f tail p j} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (other : tid ≠ pid1) (cut : h = pre ++ f :: tail)
    (birth : Birth pre f tid p)
    (live : ∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid)
    (walk : Walk rules tid p f.after tail (.reporter j) s) :
    Outside s tid ∨ ReporterState s tid p := by
  obtain ⟨⟨_,before⟩,origin⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut
  have small := (birth.statusFd_bounds before origin.machine (last_segment (cut ▸ inv.reached)).1).2
  have noGrowth := @ExecIsolation.CompleteNoGrowthProof.execNoGrowth
  have sourceAt {xs e rest} (split : tail = xs ++ e :: rest) :
      ∃ w, Invariant installed ((pre ++ [f]) ++ xs) e.before w ∧ SourceFacts ((pre ++ [f]) ++ xs) e.before ∧
        outstandingChild ((pre ++ [f]) ++ xs) = some tid ∧ ∃ v, Invariant installed (((pre ++ [f]) ++ xs) ++ [e]) e.after v := by
    have at_ : h = ((pre ++ [f]) ++ xs) ++ e :: rest := by simp [cut,split]
    obtain ⟨⟨w,before⟩,facts⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src at_
    exact ⟨w,before,facts,by simpa [split] using live xs.length (by simp [split]),Contracts.Reply.after_edge inv at_⟩
  exact (privconst% ProvableZdr.Gate.Proof.Sub.SealSite.ChildReporterArchive
    ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate.archived) (base := pre ++ [f]) walk (fun split => sourceAt split) (by
    intro xs e rest k split prev
    obtain ⟨_,before,facts,_,_⟩ := sourceAt split
    apply SetupFrame.along_uninterrupted_of_exec before facts other forkSpill forkEngine noGrowth outsideKept (by simp) birth _ prev
    intro n le
    have held := live n (by simp [split]; omega)
    simpa only [split,List.take_append_of_le_length le] using held) other small noGrowth outsideKept markerRetry

/-- A pending gate write carries the marker entry and private regions from its own fork. -/
theorem pendingMarker {h s w tid} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (other : tid ≠ pid1)
    (gate : childExecutable s tid ≠ some 4) (number : Engine.syscallNumber call.entry.context = 1) :
    ∃ p, p.statusFd < 8 ∧ MarkerWriteEntry s tid p call.entry ∧ ChildRegions s tid := by
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
  have saved := (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs
    ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  obtain ⟨pre,f,tail,p,ph,cut,birth,live,walk⟩ :=
    incarnation src.extra.childTrack inv.endpoint.refined.lifetime.domain other found
  cases ph with
  | setup j =>
    have nums := setup_call_numbers src.machine other walk.last gate call
    rw [number] at nums
    exact (by decide : (1#64).toNat ∉ ([33,117,119,302,59] : List Nat)) nums |>.elim
  | engine => exact (gate walk.last.2).elim
  | engineExit | killed | loaderDeath | reporterExit => exact (nomatch walk.last.2.symm.trans saved)
  | retired => exact (nomatch walk.last.2.symm.trans found)
  | reporter j =>
    obtain ⟨⟨_,before⟩,origin⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut
    have small := (birth.statusFd_bounds before origin.machine (last_segment (cut ▸ inv.reached)).1).2
    rcases reporterState_of_walk inv src other cut birth live walk with outside | state
    · rcases outside _ found with image | ⟨_,exits⟩
      · exact (gate image).elim
      · cases phase.symm.trans exits
    · exact ⟨p,small,markerWriteEntry walk.last state.2.1.2 saved number,state.1.regions⟩

/-- A pending gate write uses the status pipe of this incarnation and its file-free space. -/
theorem reporterWriteSource {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    KernelStop.IoFormation.ReporterWriteSource s :=
  KernelStop.IoFormation.reporterSource_of_marker (fun call => pendingMarker inv src call)

end ProvableZdr.Gate.Proof.Sub.ChildSetup
