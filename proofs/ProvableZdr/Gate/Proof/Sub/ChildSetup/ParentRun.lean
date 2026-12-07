import ProvableZdr.Gate.Proof.Sub.ChildSetup.HeaderIngress
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReporterFd

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra ChildTrack ChildExecPath SealSite.ChildGate CallSetup KernelFrame

private def resources (k : KernelData) := (k.fileTables, k.fsContexts, k.openFiles)

private theorem run_resources {k u} (edits : RunEdits k u) : resources u = resources k := by
  induction edits with
  | generated changed =>
    rcases changed.changes with ⟨_,eq | ⟨_,_,_,_,_,_,eq⟩⟩ <;> rw [eq] <;> rfl
  | repair repaired =>
    unfold Attempt.repairWrite? at repaired
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at repaired
    obtain ⟨_,_,_,_,_,_,_,_,mid,copy,rfl⟩ := repaired
    unfold KernelData.copyFilePage at copy
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
    obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copy
    rfl
  | growth grow =>
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := growStack?_eq_some grow
    unfold StackGrowth.grow
    split <;> rfl
  | syscall => rfl
  | @groupExit k pid proc signal _ _ =>
    have frame := Stored.groupExit k pid proc (.killed signal true) (k.threadsInOrder pid)
    exact (congrArg resources frame.fields : resources (storage _) = resources (storage k))
  | trans _ _ a b => exact b.trans a

private theorem parent_run_row {h s w tid pre f tail p ph i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (parent : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (other : tid ≠ pid1) (cut : h = pre ++ f :: tail) (birth : Birth pre f tid p)
    (live : ∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid)
    (walk : Walk rules tid p f.after tail ph s) : Holds rules tid p ph u := by
  have cur : u.external.current = some pid1 := by
    rcases Census.pid1_run_row_or_syscall inv parent run with row | ⟨task,entry,row,phase,issued⟩
    · exact row.current.trans parent.1
    · obtain ⟨_,_,states,_⟩ := Pid1Prov.measuredSyscall_pending inv parent issued.site run
      exact states ▸ parent.1
  have taskEq := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkParentRun
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.parent_run_task) src.machine other parent.1 cur run
  have savedEq : taskResume? u tid = taskResume? s tid := by
    cases hit : s.external.task? tid with
    | none => simp [taskResume?,taskEq,hit]
    | some t =>
      cases phase : t.phase <;> simp [taskResume?,taskEq,hit,phase,cur,parent.1,Ne.symm other]
  have image : childExecutable u tid = childExecutable s tid := by
    cases hit : s.external.task? tid with
    | none => simp [childExecutable,taskEq,hit]
    | some t =>
      have space := parent_run_space inv src.machine parent run (src.machine.peerPages.2.peers _ _ other hit).1
      simp [childExecutable,taskEq,hit,space]
  have res := run_resources (run_edits src.machine run)
  have tables : ∀ id, u.external.fileTable? id = s.external.fileTable? id := fun id =>
    congrArg (fun x => x.1.get? id) res
  have waits : childExecutable u tid ≠ some 4 → BlockedAt u tid p := by
    simpa only [BlockedAt,descriptorId,taskEq,tables,image] using walk.last.1.2
  have atArm (j) (arm : ph = .setup j ∨ ph = .reporter j) (old : SetupRow s tid p j) :
      Holds rules tid p ph u := by
    cases saved : taskResume? s tid with
    | none =>
      have empty := savedEq.trans saved
      rcases arm with rfl | rfl <;>
        simp [Holds,rules,Position,SetupRow,ReporterLoad,empty] <;> exact waits
    | some r =>
      obtain ⟨_,_,_,_,five,_⟩ := old r saved
      have gate : childExecutable s tid ≠ some 4 := by
        intro engine
        have fd := src.machine.childFds.engine tid 5 _ other engine five
        simp [ChildEngineFile,ChildStdio,Llama2c.pipeFile] at fd
      obtain ⟨task,found⟩ : ∃ t, s.external.task? tid = some t := by
        cases hit : s.external.task? tid with
        | some t => exact ⟨t,rfl⟩
        | none => simp [taskResume?,hit] at saved
      have inside : ¬ Outside s tid := by
        intro out
        rcases out task found with engine | ⟨work,exiting⟩
        · exact gate engine
        · simp [taskResume?,found,exiting] at saved
      have files : ParentFileMemory s.external u.external := .of_parent
        ⟨(KernelFrame.run src.machine run).pages,fun _ off => parent_run_space inv src.machine parent run off,
         fun _ page off bound => (page.parent_run inv src.machine parent.1 run).2 off bound⟩
      have bytes : ∀ a, taskByte u tid a = taskByte s tid a := by
        rcases arm with rfl | rfl
        · have path := (SetupFrame.along_of_exec inv src other forkSpill forkEngine
            ExecIsolation.CompleteNoGrowthProof.execNoGrowth outsideKept cut birth live walk).resolve_left inside
          exact files.task_read src.machine.peerPages.2 other path.path.storage.memory path.path.storage.regions
            path.path.storage.isolated (taskEq.trans found)
        · have state := (reporterState_of_walk inv src other cut birth live walk).resolve_left inside
          exact files.task_read src.machine.peerPages.2 other state.2.1.1.memory state.1.regions state.1.mapped
            (taskEq.trans found)
      have peer : PeerView s u tid := ⟨taskEq,savedEq,bytes,image,tables,
        fun id => congrArg (fun x => x.2.1.get? id) res,fun id file _ before _ =>
          (congrArg (fun x => x.2.2.openFiles.get? id) res).trans before⟩
      exact peer.holds walk.last
  cases ph with
  | setup j => exact atArm j (.inl rfl) walk.last.2
  | reporter j => exact atArm j (.inr rfl) walk.last.2.1
  | engine | engineExit | loaderDeath | killed | reporterExit | retired =>
    exact ⟨⟨by simpa only [Position,taskEq,image] using walk.last.1.1,waits⟩,
      by first | exact image.trans walk.last.2 | exact savedEq.trans walk.last.2 | exact taskEq.trans walk.last.2⟩

/-- A PID 1 instruction keeps the same child incarnation and walk phase, including when
the tracked task has already been released. -/
theorem childTrack_parent_run {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (parent : Control.selected s) (step : Engine.step P s (.run i) = .next u es) :
    ChildTrack rules (h ++ [⟨s,.run i,u,es⟩]) u := by
  apply ChildTrack.extend (e := ⟨s,.run i,u,es⟩) src.extra.childTrack step (headerNoChild_step inv
    src.machine src.prefixMachine src.extra.transfers src.extra.childTrack.1 (noChild_headerIngress inv src) step)
  · intro tid args n fresh call
    cases call
  · intro tid pre f tail p ph cut birth live walk _ _
    have other : tid ≠ pid1 := by
      intro eq
      have gt := birth.2.1
      subst tid
      exact (by decide : ¬ (1 < pid1.val)) gt
    have row := parent_run_row inv src parent step other cut birth live walk
    refine ⟨ph,?_,row⟩
    cases ph <;> first | exact Or.inl rfl | rfl | exact row.2

end ProvableZdr.Gate.Proof.Sub.ChildSetup
