import ProvableZdr.Gate.Proof.Sub.ChildSetup.ExitSpace
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildExitRead

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.GateSpace
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls KernelFrame Procs Walk

private theorem rawStage (sid) : Extra.ExitGroupFrame.PreservesStage (GateSpace sid) := by
  intro child c last tid task work clear out active old other cur found phase ran
  change GateSpace sid c.kernel at old
  change GateSpace sid last.kernel
  cases stage : work.stage with
  | cleanup =>
    obtain ⟨_,mid,_,edits,shape⟩ := exit_cleanup_stores active.handler.facts.waits cur found stage ran
    rw [shape]
    exact (show GateSpace sid mid from old.stores edits)
  | release =>
    obtain ⟨_,_,released⟩ := exit_release_raw cur found stage ran
    let marked := {c.kernel.modifyTask tid (fun t => {t with phase := .exiting {work with stage := .notify}})
      with current := none}
    have spaces := release_spaces (k := marked) ⟨active.handler.noKvm.files,active.handler.noKvm.vms⟩
      (fun id sock hit => active.sockets id sock hit) released
    exact fun sp hit => old sp (spaces.origin sid sp hit)
  | notify =>
    obtain ⟨_,_,_,_,ret,finish⟩ := exit_notify_exact active.handler.facts other cur found stage ran
    have same := Quiet.ExitNotify.finished rfl finish
    have spaces : last.kernel.spaces = (VM.retireExitTask c.kernel tid task.process).spaces :=
      congrArg Prod.fst (congrArg Prod.snd (congrArg Prod.snd (congrArg Prod.snd same)))
    exact old.of_eq (by simp only [KernelData.space?,spaces,(retire_storage c.kernel tid task.process).1])

private theorem rawCommit (sid) : Extra.ExitGroupFrame.PreservesCommit (GateSpace sid) := by
  intro child k tid task active old other found p status
  change GateSpace sid k at old
  exact old.of_eq (by simp only [KernelData.space?,(Stored.groupExit k task.process p status _).spaces])

/-- The child's pending exit_group may queue the group or synchronously run all its exit
stages. Both paths keep every remaining non-engine space file-free. -/
theorem exitGroup {s : KernelState} {tid answers r sid} (old : GateSpace sid s.external)
    (mi : MachineInv s) (pk : PrefixData s.external) (call : KernelData.PendingSyscall s.external tid)
    (other : tid ≠ pid1) (nr : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    GateSpace sid r.kernel := by
  obtain ⟨child,facts⟩ := mi.procs
  obtain ⟨cur,found,_⟩ := pendingSyscall_lookup call
  have prior : ExitGroupCall.Active child s.external := .of_machine mi facts
  have notInit : call.task.process ≠ .namespaceInit := fun eq => other
    (congrArg ProcessId.leaderTid ((facts.leaders _ _ found).symm.trans eq))
  rw [nr] at ran
  refine And.left (Walk.dispatch_noKvm (R := fun v => GateSpace sid v ∧ VM.NoKvm v) And.right
    (handler := fun raw => growingStacks (ExitGroup.execute (raw.arg1.setWidth 32))) rfl ?_ ran)
  intro last out body
  apply stack_retries_with
    (S := fun k => Grows s.external k ∧ ExitGroupCall.Active child k ∧ PrefixData k)
    (Q := fun _ k => GateSpace sid k ∧ VM.NoKvm k) ?_ ?_ ?_ body
  · exact ⟨.refl,prior,pk⟩
  · rintro c id start n rem stack ⟨growth,active,pc⟩ failed upper
    have quiet := growth.quiet
    have here : c.kernel.task? tid = some call.task := by simpa only [KernelData.task?,quiet.tasks] using found
    have valid := ((privconst% ProvableZdr.Gate.Proof.Machine.PrefixExitExec
      ProvableZdr.Gate.Proof.PrefixExitExec.exitGroupBody_peer) (P := fun _ => True)
      pc active.handler.ready (quiet.current.trans cur) here other notInit).2 failed
    exact ⟨growth.grow _ _ _ _ upper,active.grow ..,prefix_at_growth pc valid upper⟩
  · rintro c u value ⟨growth,active,pc⟩ finished
    have quiet := growth.quiet
    have here : c.kernel.task? tid = some call.task := by simpa only [KernelData.task?,quiet.tasks] using found
    have before := old.grows growth
    exact ⟨(Extra.ExitGroupFrame.group (Q := GateSpace sid) (rawStage sid) (rawCommit sid)
      active before (quiet.current.trans cur) here other finished).2,
      ((((privconst% ProvableZdr.Gate.Proof.Machine.PrefixExitExec ProvableZdr.Gate.Proof.PrefixExitExec.exitGroupBody_peer)
        (P := fun _ => True) pc active.handler.ready (quiet.current.trans cur) here other notInit).1
          finished).1.prefixData pc).noKvm⟩

end ProvableZdr.Gate.Proof.Sub.ChildSetup.GateSpace
