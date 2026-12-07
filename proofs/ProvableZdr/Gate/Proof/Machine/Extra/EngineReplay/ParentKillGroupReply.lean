import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExitWorkReply
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentKillGroupKernel
import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillComplete
import ProvableZdr.Gate.Proof.Machine.Fields.Pid1

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.ExitCommit
open Spec Spec.Gate LinuxUser LinuxUserProofs Walk KfSigkill

private theorem deliver {s u : KernelState} {tid events es} (old : ChildExitCommitments s.external)
    (leaders : Procs.TaskLeaders s.external) (ready : Files.DeliveryReady s.external)
    (ran : Engine.deliverSignals P s tid events = .next u es) : ChildExitCommitments u.external := by
  obtain ⟨v,more,steps,refresh⟩ := KernelFrame.delivery_end ready ran
  obtain ⟨_,eq,finish⟩ := onUserReturn_setter refresh
  cases eq
  exact ((ChildExitCommitments.scan steps old leaders).1).setter finish

theorem complete {s u : KernelState} {tid es} {r : Syscalls.Result}
    (old : ChildExitCommitments r.kernel) (leaders : Procs.TaskLeaders r.kernel)
    (ready : Files.DeliveryReady r.kernel) (noRestore : ∀ ctx fp, r.outcome ≠ .restores ctx fp)
    (ran : Engine.completeSyscall P s tid r = .next u es) : ChildExitCommitments u.external := by
  cases out : r.outcome with
  | returns v =>
    obtain ⟨call,_,_,dead,delivery⟩ := completeSyscall_return_delivery out ran
    have hit : r.kernel.task? tid = some call.task := Option.eq_some_of_isSome call.present
    have frame : SetterFrame r.kernel (r.kernel.setTask tid {call.task with phase := .user}) :=
      setter_setTask (.refl _) hit (by unfold taskSignalView; rw [dead]; rfl)
    refine deliver (old.setter frame) (leaders_of_setter frame leaders) ?_ delivery
    refine ⟨ready.root,?_,ready.actions⟩
    change ((r.kernel.setTask tid {call.task with phase := .user}).task? pid1).map _ = _
    rw [task?_setTask]
    split
    · rename_i eq
      subst tid
      simpa only [hit,Option.map_some] using ready.init
    · exact ready.init
  | executes e sp =>
    simp only [Engine.completeSyscall, out, Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    split at ran <;> try contradiction
    exact deliver old leaders ready ran
  | restores x f => exact (noRestore x f out).elim
  | blocked =>
    obtain ⟨pv,tv⟩ := completeSyscall_blocked_signalView out ran
    have groups : u.external.processes = r.kernel.processes := congrArg Prod.fst pv
    exact old.setter ⟨tv,fun id => by simp only [KernelData.process?,groups]⟩
  | exits => exact (completeSyscall_exits out ran).1 ▸ old

theorem fork {k u : KernelData} (old : ChildExitCommitments k) (frame : ForkRows.Frame k u) :
    ChildExitCommitments u := by
  cases frame with
  | unchanged => exact old
  | @allocated u id parent child group newGroup other found groupFound res rows =>
    intro tid work off hit
    rw [rows.task?_eq] at hit
    split at hit
    · obtain ⟨ctx,ph⟩ := rows.parked
      simp [Task.exitWork,ph] at hit
    · rename_i ne
      -- Only PID 1's row is settled, and `tid` is not PID 1.
      rw [if_neg (Ne.symm off)] at hit
      have groups : u.process? tid.toProcessId = k.process? tid.toProcessId := by
        simp only [KernelData.process?,rows.groups,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert]
        split
        · rename_i eq
          exact (ne (congrArg ProcessId.leaderTid (Std.LawfulEqCmp.eq_of_compare eq))).elim
        · rfl
      simpa only [groupExitOf,groups] using old off hit

theorem kill {h s w answers u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (old : ChildExitCommitments s.external) (ref : KernelData.PendingSyscall s.external pid1)
    (pending : s.external.pendingSyscall? pid1 = some ref)
    (nr : (Engine.syscallNumber ref.entry.context).toNat = 62)
    (step : Engine.step P s (.reply answers) = .next u es) : ChildExitCommitments u.external := by
  obtain ⟨cur,atP,ph⟩ := pendingSyscall_lookup ref
  obtain ⟨i,q,child,chosen,record,_,childAt,lo,_,_,_,_,group,_⟩ :=
    (inv.endpoint.refined.kill.pending ref.task ref.entry atP (.inl ph) nr).1
  have call : ∃ c, (Edge.mk s (.reply answers) u es).call = some c ∧ c.tid = pid1 ∧ c.nr = 62 := by
    simp [Edge.call,cur,pending,nr]
  obtain ⟨c,seen,who,num⟩ := call
  have same := parentKillFrame inv src step seen who num
  intro tid work off hit
  obtain ⟨after,row,workAt⟩ := Option.bind_eq_some_iff.mp hit
  have view := same.phases tid off
  rw [row,Option.map_some] at view
  obtain ⟨before,was,phase⟩ := Option.map_eq_some_iff.mp view.symm
  have exits : before.phase = .exiting work := by
    cases p : after.phase <;> simp [Task.exitWork,p] at workAt
    exact phase.trans (p.trans (congrArg Task.Phase.exiting workAt))
  obtain ⟨tracked,facts⟩ := src.machine.procs
  have taskMem := Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some was)
  have groupMem := Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some group)
  have domain := (facts.domain.task tid taskMem).resolve_left off
  have grp := facts.domain.group child.toProcessId groupMem
  have other : child.toProcessId ≠ .namespaceInit := fun eq => by
    have one := congrArg ProcessId.val eq
    change child.val = 1 at one
    omega
  have eq : child.toProcessId = tid.toProcessId := by simpa only [← domain,Option.map_some,Option.some.injEq] using grp.resolve_left other
  obtain rfl : child = tid := congrArg ProcessId.leaderTid eq
  rw [groupExitOf,lateParentKillGroup inv src step seen who num chosen record childAt was exits]
  exact old off (by rw [was]; simp [Task.exitWork,exits])

end ProvableZdr.Gate.Proof.Extra.EngineReplay.ExitCommit
