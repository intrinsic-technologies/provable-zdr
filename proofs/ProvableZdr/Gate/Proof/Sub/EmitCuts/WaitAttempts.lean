import ProvableZdr.Gate.Proof.Sub.EmitCuts.WaitReturn
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WaitPeers
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentWait
import ProvableZdr.Gate.Proof.Sub.ParkedPid1.Transport
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Kept
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ReadPeers
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WaitKinds

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
open Spec Spec.Gate LinuxUser LinuxUserProofs HandlerWalks Extra.EngineReplay

/-- With a second task present the process domain consists of PID 1 and its
live group. A wait cannot reap a zombie in that state. -/
private theorem no_zombie {h s w tid t} (inv : Invariant installed h s w) (mi : MachineInv s)
    (other : tid ≠ pid1) (present : s.external.task? tid = some t)
    {id g} (group : s.external.process? id = some g) : g.exitStatus.isSome ≠ true := by
  intro dead
  by_cases root : id = .namespaceInit
  · subst id
    obtain ⟨p,found,_,live,_⟩ := inv.endpoint.pid1Process.group
    cases Option.some.inj (group.symm.trans found)
    simp [Process.exitStatus,live] at dead
  obtain ⟨_,facts⟩ := mi.procs
  have memT : tid ∈ s.external.tasks :=
    Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some present)
  have memG : id ∈ s.external.processes :=
    Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some group)
  have child := (facts.domain.task tid memT).resolve_left other
  have held := (facts.domain.group id memG).resolve_left root
  rw [←child] at held
  have idEq : id = tid.toProcessId := by simpa using held
  have valid := facts.tasks
  simp only [KernelData.tasksValid,Bool.and_eq_true] at valid
  have reached := List.all_eq_true.mp valid.2 (tid,t) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr present)
  simp only [Bool.and_eq_true] at reached
  have live : (s.external.process? t.process).any (·.exitStatus.isNone) = true := reached.1.1.1.1.1.2
  rw [facts.leaders tid t present,←idEq,group] at live
  cases st : g.exitStatus <;> simp [st] at live dead

private abbrev Delivery : Tid → Edge → Bool := privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.deliveredKill

private theorem wait_no_delivery {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (issued : Cleanup.IssuedCall h ⟨s,d,u,es⟩ c)
    (nr : c.nr = 61) (tid : Tid) (other : tid ≠ pid1) :
    Delivery tid ⟨s,d,u,es⟩ = false := by
  cases found : s.external.task? tid with
  | none => exact noDeliveryOfAbsent (e := ⟨s,d,u,es⟩) found
  | some t =>
    rcases issued.packet with ⟨a,rfl,_⟩ | ⟨a,task,entry,wt,rfl,parent,blocked,_,_,_,num,_⟩
    · obtain ⟨p,hit,num,_,_⟩ := Contracts.Attempt.call_reply rfl issued.observed
      revert p hit num
      rw [issued.parent]
      intro p hit num _
      obtain ⟨r,ran,finish⟩ := launch_reply_dispatch inv hit step
      have quiet (t) (row : r.kernel.task? pid1 = some t) :=
        (Fields.Pid1.replyHandler inv mi p hit ran).1.quiet.not_pending row
      rw [show Engine.syscallNumber p.entry.context = 61 from BitVec.eq_of_toNat_eq (num.symm.trans nr)] at ran
      have effect := (privconst% ProvableZdr.Gate.Proof.Sub.HandlerWalks.WaitPeers ProvableZdr.Gate.Proof.Sub.HandlerWalks.wait_dispatch)
        p.selected inv.endpoint.noKvm ran
      obtain ⟨shape,_,_,kept | ⟨_,_,group,dead,_⟩⟩ := effect
      · have peers := kept.trans (kernelPeers_of_completion shape quiet finish)
        apply noDeliveryOfRows (e := ⟨s,.reply a,u,es⟩) (Contracts.Reply.wait_reply_events inv ran finish) (peers.tasks tid other)
        exact peers.groups _ (by intro eq; apply other; cases tid; exact congrArg Tid.mk (congrArg ProcessId.val eq))
      · exact (no_zombie inv mi other found group dead).elim
    · obtain ⟨target,addr,usage,rfl⟩ := (inv.sourceFacts.extra.stop.pid1WaitArgs parent blocked).wait4
        (BitVec.eq_of_toNat_eq (num.symm.trans nr))
      obtain ⟨next,_,scan⟩ := pid1WaitScan inv.sourceFacts other found parent blocked step
      obtain ⟨state,empty⟩ := scan_shape parent scan step
      apply noDeliveryOfRows (e := ⟨s,.resume pid1 a,u,es⟩) empty _ (by change u.external.process? _ = _; rw [state]; rfl)
      change u.external.task? tid = _
      rw [state]
      change (s.external.tasks.insert pid1 _).get? tid = _
      simp only [Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert]
      split
      · rename_i eq
        exact (other (Std.LawfulEqCmp.eq_of_compare (cmp := compare) eq).symm).elim
      · rfl

theorem wait_cut {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (issued : Cleanup.IssuedCall h ⟨s,d,u,es⟩ c)
    (nr : c.nr = 61) (tid : Tid) (other : tid ≠ pid1) (window : List Edge) :
    deadlinePrefix tid (window ++ [⟨s,d,u,es⟩]) = deadlinePrefix tid window := by
  apply ignoredCut window _ (wait_no_delivery inv mi step issued nr tid other)
  change (Edge.mk s d u es).call.any _ = false
  simp [issued.observed,nr]

end ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
