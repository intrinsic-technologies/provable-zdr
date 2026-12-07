import ProvableZdr.Gate.Proof.Machine.Extra.ChildForkDomain
import ProvableZdr.Gate.Proof.Machine.Extra.ChildDomain
import ProvableZdr.Gate.Proof.Machine.Extra.StaleWait
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4Collect
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

def Wait61Blocked (s : KernelState) : Prop :=
  ∀ t e reason, s.external.task? pid1 = some t → t.phase = .blocked e reason →
      Engine.syscallNumber e.context = 61 → ∃ target addr usage, reason = .child target addr usage

def ChildWaitArguments (s : KernelState) : Prop :=
  ∀ t e target addr usage, s.external.task? pid1 = some t →
      t.phase = .blocked e (.child target addr usage) → usage = 0 ∧
      ∃ child : Tid, ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = child.val ∧
        (target = .pid child ∨ target = .stalePid)

/-- The observed successful wait clears the history's index. The kernel's
parent-only task table supplies the independent physical conclusion. -/
theorem collected_wait4 {h s u answers es args} {tid : Tid} (tracked : outstandingChild h = some tid)
    (other : tid ≠ pid1)
    (seen : (Edge.mk s (.resume pid1 answers) u es).call = some ⟨pid1,61,args,some (Int.ofNat tid.val)⟩)
    (arg : args.arg1 = BitVec.ofNat 64 tid.val) (flags : args.arg3 = 0)
    (parentOnly : ∀ {id task}, u.external.task? id = some task → id = pid1) :
    let hist := h ++ [⟨s,.resume pid1 answers,u,es⟩]
    outstandingChild hist = none ∧ u.external.task? tid = none ∧ TaskBound hist u := by
  refine ⟨?_,?_,?_⟩
  · rw [outstandingChild_snoc]
    simp [childAfter,seen,tracked,arg,flags]
  · cases row : u.external.task? tid with
    | none => rfl
    | some task => exact (other (parentOnly row)).elim
  · exact fun _ _ different row => (different (parentOnly row)).elim

/-- With the child's process already gone, the resumed parent cannot
introduce a new child task. This also covers a later stale-PID retry. -/
theorem parentOnly_after_missing_wait4 {h s w u es answers tid} (inv : Invariant installed h s w)
    (mi : MachineInv s) (tracked : outstandingChild h = some tid)
    (missing : s.external.process? tid.toProcessId = none)
    (step : Engine.step P s (.resume pid1 answers) = .next u es) {id task}
    (row : u.external.task? id = some task) : id = pid1 := by
  apply Classical.byContradiction
  intro other
  obtain ⟨_,_,_,_,_,_,_,_,_,history,_,_⟩ := (KernelFrame.resume mi step).trace
  obtain ⟨old,was,_⟩ := history.others id task other row
  have bound := TaskBound.of_domain inv.endpoint.refined.lifetime.domain id old other was
  cases Option.some.inj (tracked.symm.trans bound)
  obtain ⟨_,facts⟩ := mi.procs
  exact missing_wait_leader_absent missing (facts.leaders _) facts.tasks
    (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some was))

/-- The remaining case would report a successful collection while the
matching source process is still live. -/
def CollectingWait4 (h : List Edge) (s u : KernelState) (answers : List Answer) (es : List Event) : Prop :=
  ∀ {tid : Tid} {args proc}, outstandingChild h = some tid →
    (Edge.mk s (.resume pid1 answers) u es).call = some ⟨pid1,61,args,some (Int.ofNat tid.val)⟩ →
    args.arg1 = BitVec.ofNat 64 tid.val → args.arg3 = 0 →
    s.external.process? tid.toProcessId = some proc → proc.exitStatus = none →
    ∀ {id task}, u.external.task? id = some task → id = pid1

/-- The matching zombie's physical removal and the observed positive result
give all three conclusions about this child at the end of its own wait. -/
theorem collected_wait4_of_zombie {h s w u tid proc status answers es args}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (tracked : outstandingChild h = some tid) (group : s.external.process? tid.toProcessId = some proc)
    (dead : proc.exitStatus = some status) (step : Engine.step P s (.resume pid1 answers) = .next u es)
    (seen : (Edge.mk s (.resume pid1 answers) u es).call = some ⟨pid1,61,args,some (Int.ofNat tid.val)⟩)
    (arg : args.arg1 = BitVec.ofNat 64 tid.val) (flags : args.arg3 = 0) :
    let hist := h ++ [⟨s,.resume pid1 answers,u,es⟩]
    outstandingChild hist = none ∧ u.external.task? tid = none ∧ TaskBound hist u := by
  obtain ⟨lo,_,_⟩ := ChildFds.engine_fork_origin inv tracked
  have other : tid ≠ pid1 := fun eq => by have one : tid.val = 1 := congrArg Tid.val eq; omega
  obtain ⟨_,facts⟩ := mi.procs
  have parent := facts.parents _ proc group (fun eq => by have one : tid.val = 1 := congrArg ProcessId.val eq; omega)
  exact collected_wait4 tracked other seen arg flags (fun row =>
    KernelStop.parent_only_after_reap inv mi group parent dead step row)

/-- The two block-formation facts have distinct uses. The syscall number
selects a child wait. Its saved arguments identify the target of that wait,
including a PID marked stale after a previous reap. -/
theorem parentOnly_of_wait4_block {h s w u es answers tid args} (inv : Invariant installed h s w)
    (mi : MachineInv s) (step : Engine.step P s (.resume pid1 answers) = .next u es)
    (tracked : outstandingChild h = some tid)
    (seen : (Edge.mk s (.resume pid1 answers) u es).call = some ⟨pid1,61,args,some (Int.ofNat tid.val)⟩)
    (arg : args.arg1 = BitVec.ofNat 64 tid.val)
    (waits : Wait61Blocked s ∧ ChildWaitArguments s) :
    ∀ {id task}, u.external.task? id = some task → id = pid1 := by
  obtain ⟨_,t,entry,reason,found,phase,number,regs,_⟩ := Contracts.Attempt.call_resume
    (e := ⟨s,.resume pid1 answers,u,es⟩) rfl seen
  have nr : Engine.syscallNumber entry.context = 61 := BitVec.toNat_inj.mp number.symm
  obtain ⟨wait_at_61,waitArgs⟩ := waits
  obtain ⟨target,addr,usage,rfl⟩ := wait_at_61 t entry reason found phase nr
  obtain ⟨rfl,child,saved,mode⟩ := waitArgs t entry target addr usage found phase
  obtain ⟨lo,hi,_⟩ := ChildFds.engine_fork_origin inv tracked
  rcases mode with rfl | rfl
  · have arg1 : (Engine.syscallArguments entry.context).arg1 = BitVec.ofNat 64 tid.val := by
      change args = Engine.syscallArguments entry.context at regs
      rwa [← regs]
    have fit : tid.val < 2^32 := Nat.lt_trans hi (by decide)
    have idVal : child.val = tid.val := by
      rw [← saved,arg1]
      simp [Nat.mod_eq_of_lt fit]
    have id : child = tid := congrArg Tid.mk idVal
    subst child
    obtain ⟨_,facts⟩ := mi.procs
    have different : tid ≠ pid1 := fun eq => by have one : tid.val = 1 := congrArg Tid.val eq; omega
    have parent := fun p (hit : s.external.process? tid.toProcessId = some p) =>
      facts.parents _ p hit (fun eq => by have one : tid.val = 1 := congrArg ProcessId.val eq; omega)
    have alone := Cleanup.resumed_wait_observation_domain inv step seen rfl found phase tracked different
      parent (facts.leaders tid) facts.tasks facts.groups
    intro id task hit
    exact (alone.task id (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some hit))).resolve_right nofun
  · exact (Int.not_lt.mpr (Int.natCast_nonneg tid.val)
      (stale_wait_not_collected mi found phase step seen rfl)).elim

private theorem TaskBound.resume_collecting {h s w u es answers who} (inv : Invariant installed h s w) (mi : MachineInv s)
    (waits : who = pid1 → CollectingWait4 h s u answers es)
    (step : Engine.step P s (.resume who answers) = .next u es) :
    TaskBound (h ++ [⟨s,.resume who answers,u,es⟩]) u := by
  let e : Edge := ⟨s,.resume who answers,u,es⟩
  by_cases same : childAfter (outstandingChild h) e = outstandingChild h
  · apply (TaskBound.of_domain inv.endpoint.refined.lifetime.domain).preserve (e := e) same
    intro t now hit
    obtain ⟨_,ran,final⟩ := Resume.resume_cases step
    obtain ⟨_,facts⟩ := mi.procs
    obtain ⟨_,_,_,_,_,_,res⟩ := Resume.resume_rows
      (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) mi.sockets (facts.waits who) ran
    change u.external.task? t = some now at hit
    rw [final] at hit
    exact (res.tasks t now hit).imp fun _ row => row.1
  · rcases changes_child same with ⟨args,n,seen,_⟩ | ⟨tid,args,tracked,seen,arg,flags⟩
    · obtain ⟨owner,t,entry,reason,found,phase,number,_,_⟩ := Contracts.Attempt.call_resume (e := e) rfl seen
      change pid1 = who at owner
      subst who
      exact (mi.pid1Ctx.blocked_number found phase number.symm).elim
    · have owner : pid1 = who := (Contracts.Attempt.call_resume (e := e) rfl seen).1
      subst who
      obtain ⟨lo,_,_⟩ := ChildFds.engine_fork_origin inv tracked
      have other : tid ≠ pid1 := fun eq => by have one : tid.val = 1 := congrArg Tid.val eq; omega
      cases group : s.external.process? tid.toProcessId with
      | none =>
        exact (collected_wait4 tracked other seen arg flags (parentOnly_after_missing_wait4 inv mi tracked group step)).2.2
      | some proc =>
        cases status : proc.exitStatus with
        | some code => exact (collected_wait4_of_zombie inv mi tracked group status step seen arg flags).2.2
        | none => exact (collected_wait4 tracked other seen arg flags (waits rfl tracked seen arg flags group status)).2.2

/-- The physical domain needed by the successor `ChildSetup` projection, for
all accepted engine decisions. A collecting retry uses the parent-only target task table. -/
theorem TaskBound.step_collecting {h s w u es d} (inv : Invariant installed h s w) (mi : MachineInv s)
    (target : MachineInv u)
    (waits : ∀ answers, d = .resume pid1 answers → CollectingWait4 h s u answers es)
    (step : Engine.step P s d = .next u es) : TaskBound (h ++ [⟨s,d,u,es⟩]) u := by
  have old := TaskBound.of_domain inv.endpoint.refined.lifetime.domain
  cases d with
  | run _ => exact old.run mi step
  | reply _ => exact TaskBound.reply inv mi target step
  | resume who answers =>
    apply TaskBound.resume_collecting inv mi _ step
    rintro rfl
    exact waits answers rfl
  | schedule _ => exact old.schedule mi step
  | network _ _ => exact old.network step
  | trigger id answers =>
    rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
    contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    obtain ⟨_,facts⟩ := mi.procs
    rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
    contradiction

end ProvableZdr.Gate.Proof.Extra.ChildTrack
