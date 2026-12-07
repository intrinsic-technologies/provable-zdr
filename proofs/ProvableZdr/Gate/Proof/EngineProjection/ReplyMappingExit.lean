import ProvableZdr.Gate.Proof.EngineProjection.ReplyMappingSteps
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildExitRead
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRowsExit

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls KernelFrame Procs Walk
open Sub.PhaseWindows Sub.PhaseWindows.ChildReadsIO Sub.PhaseWindows.ChildExitRead

private theorem initialHeld {s : KernelState} (mi : MachineInv s) (pk : PrefixData s.external) :
    Pid1Held s.external := by
  obtain ⟨t,row,_,live,_⟩ := mi.pid1.pid1Process.task
  exact ⟨t,row,pk.bssValid.pid1Space t row,by simp [Task.holdsResources,live]⟩

private theorem stageSpace {c last : Context} {child tid task work clear out}
    (active : ExitGroupCall.Active child c.kernel) (held : Pid1Held c.kernel) (plain : Space0Plain c.kernel)
    (peer : tid ≠ pid1) (sel : c.kernel.current = some tid) (row : c.kernel.task? tid = some task)
    (ran : (Exit.advance work clear).run c = .ok (out,last)) :
    last.kernel.space? ⟨0⟩ = c.kernel.space? ⟨0⟩ := by
  cases st : work.stage with
  | cleanup =>
    obtain ⟨_,mid,_,stores,shape⟩ := exit_cleanup_stores active.handler.facts.waits sel row st ran
    rw [shape]
    exact stores_space0 (u := mid) plain stores
  | release =>
    obtain ⟨_,_,released⟩ := exit_release_raw sel row st ran
    let marked := c.kernel.modifyTask tid (fun t => {t with phase := .exiting {work with stage := .notify}})
    let k := {marked with current := none}
    obtain ⟨t,found,zero,live⟩ := held
    have atK : k.task? pid1 = some t := by
      change (c.kernel.modifyTask tid _).task? pid1 = _
      rw [Procs.task?_modifyTask,ite_eq_right peer]
      exact found
    have spaces := release_spaces (k := k) (by exact ⟨active.handler.noKvm.files,active.handler.noKvm.vms⟩)
      (fun sid sock got => active.sockets sid sock got) released
    rw [← zero]
    exact spaces.held pid1 t atK live
  | notify =>
    obtain ⟨_,_,_,_,ret,finish⟩ := exit_notify_exact active.handler.facts peer sel row st ran
    have resources := Quiet.ExitNotify.finished rfl finish
    have fs : last.kernel.spaces = (VM.retireExitTask c.kernel tid task.process).spaces :=
      congrArg (fun x => x.2.2.2.1) resources
    have spaces := (retire_storage c.kernel tid task.process).1
    change last.kernel.spaces.get? ⟨0⟩ = c.kernel.spaces.get? ⟨0⟩
    rw [fs]
    exact congrArg (fun table => table.get? (⟨0⟩ : AddressSpaceId)) spaces

private structure ExitMappings (base k : KernelData) : Prop where
  steps : ParentVmSteps base k
  held : Pid1Held k
  plain : Space0Plain k

private theorem ExitMappings.idle {base k} (old : ExitMappings base k) :
    ExitMappings base {k with current := none} := ⟨old.steps.space rfl,old.held,old.plain⟩

private theorem ExitMappings.unidle {base k} (old : ExitMappings base {k with current := none}) :
    ExitMappings base k := ⟨old.steps.space rfl,old.held,old.plain⟩

private theorem stageMappings {base} : Extra.ExitGroupFrame.PreservesStage (ExitMappings base) := by
  intro child c last tid task work clear out active old peer sel row phase ran
  have now := ExitMappings.unidle (k := c.kernel) old
  have eq := stageSpace active now.held now.plain peer sel row ran
  exact (show ExitMappings base last.kernel from ⟨now.steps.space eq,
    (stage_step active now.held peer sel row phase ran).held now.held,now.plain.of_eq eq⟩).idle

private theorem commitMappings {base} : Extra.ExitGroupFrame.PreservesCommit (ExitMappings base) := by
  intro child k tid task active old peer row p status
  have now := ExitMappings.unidle (k := k) old
  have stored := Stored.groupExit k task.process p status (k.threadsInOrder task.process)
  have eq : (VM.startGroupExitMembers k task.process p status (k.threadsInOrder task.process)).space? ⟨0⟩ =
      k.space? ⟨0⟩ := by simp only [KernelData.space?,stored.spaces]
  exact (show ExitMappings base _ from ⟨now.steps.space eq,(commit_step active peer row p status).held now.held,
    now.plain.of_eq eq⟩).idle

private abbrev exitGroupBody := @(privconst% ProvableZdr.Gate.Proof.Machine.PrefixExitExec
  ProvableZdr.Gate.Proof.PrefixExitExec.exitGroupBody_peer)

theorem exitGroupMappingSteps {s : KernelState} {tid answers r} (mi : MachineInv s) (pk : PrefixData s.external)
    (call : KernelData.PendingSyscall s.external tid) (peer : tid ≠ pid1)
    (nr : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ParentVmSteps s.external r.kernel := by
  obtain ⟨child,facts⟩ := mi.procs
  obtain ⟨cur,found,_⟩ := pendingSyscall_lookup call
  have prior : ExitGroupCall.Active child s.external := .of_machine mi facts
  have other : call.task.process ≠ .namespaceInit := fun eq => peer
    (congrArg ProcessId.leaderTid ((facts.leaders _ _ found).symm.trans eq))
  rw [nr] at ran
  refine (Walk.dispatch_noKvm (R := fun v => ExitMappings s.external v ∧ VM.NoKvm v) And.right
    (handler := fun raw => growingStacks (ExitGroup.execute (raw.arg1.setWidth 32))) rfl ?_ ran).1.steps
  intro last out body
  refine stack_retries_with
    (S := fun k => Grows s.external k ∧ ExitGroupCall.Active child k ∧ PrefixData k ∧ ExitMappings s.external k)
    (Q := fun _ k => ExitMappings s.external k ∧ VM.NoKvm k)
    ⟨.refl,prior,pk,⟨.refl,initialHeld mi pk,.of_prefix pk⟩⟩ ?_ ?_ body
  · rintro c id start count rem stack ⟨growth,active,pc,kept⟩ failed upper
    have qc := growth.quiet
    have here : c.kernel.task? tid = some call.task := by simpa only [KernelData.task?,qc.tasks] using found
    have valid := (exitGroupBody (P := fun _ => True) pc active.handler.ready (qc.current.trans cur) here peer other).2 failed
    have grown := Quiet.grow c.kernel ⟨id⟩ start count stack.permissions stack.kind
    have pre := prefix_at_growth pc valid upper
    exact ⟨growth.grow _ _ _ _ upper,active.grow ..,pre,
      ⟨kept.steps.grow valid upper,kept.held.of_row (by simp only [KernelData.task?,grown.tasks]),.of_prefix pre⟩⟩
  · rintro c u val ⟨growth,active,pc,kept⟩ run
    have qc := growth.quiet
    have here : c.kernel.task? tid = some call.task := by simpa only [KernelData.task?,qc.tasks] using found
    exact ⟨ExitMappings.unidle (k := u.kernel) (Extra.ExitGroupFrame.group (Q := ExitMappings s.external)
      stageMappings commitMappings active kept.idle (qc.current.trans cur) here peer run).2,
      (((exitGroupBody (P := fun _ => True) pc active.handler.ready (qc.current.trans cur) here peer other).1 run).1.prefixData pc).noKvm⟩

/-- Later replies advance a single exit stage. Its retry uses the same certified
boundary, and PID 1 still holds its own space when the child releases resources. -/
theorem exitStageMappingSteps {s : KernelState} {tid task work answers r}
    (mi : MachineInv s) (pk : PrefixData s.external) (peer : tid ≠ pid1)
    (selected : s.external.current = some tid) (found : s.external.task? tid = some task)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r) :
    ParentVmSteps s.external r.kernel := by
  obtain ⟨child,facts⟩ := mi.procs
  have other : task.process ≠ .namespaceInit := fun eq => peer
    (congrArg ProcessId.leaderTid ((facts.leaders _ _ found).symm.trans eq))
  have active : ExitGroupCall.Active child s.external := .of_machine mi facts
  obtain ⟨last,body,eq⟩ := Walk.runOutcome_ok ran
  rw [eq]
  unfold Syscalls.advanceExit at body
  apply stack_retries_with
    (S := fun k => Grows s.external k ∧ ExitGroupCall.Active child k ∧ PrefixData k ∧ ExitMappings s.external k)
    (Q := fun _ k => ParentVmSteps s.external k) _ _ _ body
  · exact ⟨.refl,active,pk,⟨.refl,initialHeld mi pk,.of_prefix pk⟩⟩
  · rintro c id start count rem stack ⟨growth,act,pre,kept⟩ failed upper
    have qc := growth.quiet
    have here : c.kernel.task? tid = some task := by simpa only [KernelData.task?,qc.tasks] using found
    have valid := (((privconst% ProvableZdr.Gate.Proof.Machine.PrefixExitExec ProvableZdr.Gate.Proof.PrefixExitExec.exitAdvance_peer)
      (P := fun _ => True) pre (qc.current.trans selected) here peer other).2 failed).1
    have grown := Quiet.grow c.kernel ⟨id⟩ start count stack.permissions stack.kind
    have next := prefix_at_growth pre valid upper
    exact ⟨growth.grow _ _ _ _ upper,act.grow ..,next,
      ⟨kept.steps.grow valid upper,kept.held.of_row (by simp only [KernelData.task?,grown.tasks]),.of_prefix next⟩⟩
  · rintro c v out ⟨growth,act,pre,kept⟩ ok
    have qc := growth.quiet
    have here : c.kernel.task? tid = some task := by simpa only [KernelData.task?,qc.tasks] using found
    exact kept.steps.space (stageSpace act kept.held kept.plain peer (qc.current.trans selected) here ok)

end ProvableZdr.Gate.Proof.EngineProjectionCases
