import ProvableZdr.Gate.Proof.Sub.ChildSetup.SpaceExec
import ProvableZdr.Gate.Proof.Sub.ChildSetup.SpaceExecFailure
import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply
import ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupWalkSource
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.CompleteNoGrowth
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildForkSpill
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildForkEngine
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildOutside

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Extra ChildTrack
open ChildExecPath ExecIsolation SealSite.ChildGate

/-- At an execve entry the live child is in setup, before the reporter or engine runs. -/
private theorem execPath {h s w tid} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (gate : childExecutable s tid ≠ some 4)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 59) :
    PathState s tid := by
  obtain ⟨_,row,_⟩ := pendingSyscall_lookup call
  obtain ⟨pre,f,tail,p,ph,cut,birth,live,walk⟩ :=
    incarnation src.extra.childTrack inv.endpoint.refined.lifetime.domain other row
  have saved := (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  cases ph with
  | setup j =>
    have state := SetupFrame.along_of_exec inv src other forkSpill forkEngine
      CompleteNoGrowthProof.execNoGrowth outsideKept cut birth live walk
    exact (state.resolve_left (OutsideFrame.pending_inside src.machine other call nr)).path
  | engine => exact (gate walk.last.2).elim
  | retired => exact (nomatch walk.last.2.symm.trans row)
  | engineExit | killed | loaderDeath | reporterExit => exact (nomatch walk.last.2.symm.trans saved)
  | reporter j =>
    have listed := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply
      ProvableZdr.Gate.Proof.Extra.ChildTrack.reporter_number) walk.last call
    rw [nr] at listed
    exact (by decide : ¬ (59#64 = 1 ∨ 59#64 = 34 ∨ 59#64 = 231)) listed |>.elim

/-- A committed exec has one child owner. Its newly installed space executes inode 4. -/
theorem GateSpace.exec : GateSpace.ExecPreserves := by
  intro h s w sid tid answers r old off inv src other call gate pending nr ran
  by_cases commit : ∃ ip sp, r.outcome = .executes ip sp
  · obtain ⟨ip,sp,out⟩ := commit
    have mi := src.machine
    have saved := (execPath inv src other gate call nr).saved mi other call nr
    obtain ⟨t,row,exe⟩ := committed_engine inv mi other call nr (saved.address call) saved.1 ran out
    have owned := KfFields.Spaces.OwnedExec.dispatch inv mi (GateSpace.owners inv src) call nr ran
    intro retained hit nonengine
    obtain ⟨id,owner,child,found,space,_⟩ := (owned sid retained hit).resolve_left off
    have same : id = tid := by
      apply Classical.byContradiction
      intro distinct
      obtain ⟨prior,was⟩ := (exec_reply_frame call mi pending nr ran).1 id owner distinct found
      have dom {i task} (ne : i ≠ pid1) (row : s.external.task? i = some task) :=
        (inv.endpoint.refined.lifetime.domain.task i (Std.TreeMap.mem_iff_isSome_getElem?.mpr
          (Option.isSome_of_eq_some row))).resolve_left ne
      exact distinct (Option.some.inj ((dom child was).trans (dom other (pendingSyscall_lookup call).2.1).symm))
    subst id
    cases Option.some.inj (row.symm.trans found)
    rw [space,hit,Option.bind_some] at exe
    exact (nonengine exe).elim
  · exact old.noncommit src.machine call nr ran (fun ip sp eq => commit ⟨ip,sp,eq⟩)

/-- Every retained pre-exec child space omits inode 7, including during exit cleanup. -/
theorem preExecUnmapped7 {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    ∀ tid t sp, tid ≠ pid1 → s.external.task? tid = some t → childExecutable s tid ≠ some 4 →
      s.external.space? t.space = some sp →
      ∀ pair ∈ sp.mappings.toList, ∀ page, pair.2.kind.filePage? = some page → page.file ≠ 7 := by
  intro tid t sp other row gate mapped
  exact GateSpace.omits_of_exec GateSpace.exec inv src other row gate mapped sp mapped

end ProvableZdr.Gate.Proof.Sub.ChildSetup
