import ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupSchedule
import ProvableZdr.Gate.Proof.Machine.Extra.ChildSignalRow
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackStep

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- On either side of a quiet switch the moving child has the same usable
context and resources. Its installed or parked task cannot be blocked. -/
private theorem switched_holds {s u : KernelState} {tid p ph before after r}
    (frame : KernelFrame.Schedule s.external u.external) (old : Holds rules tid p ph s)
    (was : s.external.task? tid = some before) (hit : u.external.task? tid = some after)
    (space : after.space = before.space) (files : after.fileTable = before.fileTable)
    (fs : after.fsContext = before.fsContext) (live : taskResume? s tid = some r)
    (saved : taskResume? u tid = taskResume? s tid)
    (unblocked : ∀ entry wait, after.phase ≠ .blocked entry wait) : Holds rules tid p ph u := by
  have bytes (a bs) : taskBytes u tid a bs ↔ taskBytes s tid a bs := by
    simp only [taskBytes,taskByte,hit,was,Option.bind_eq_bind,Option.bind_some,space,
      KernelData.space?,frame.stored.spaces,frame.stored.backing]
  have image := childExecutable_of_task frame.tasks.exe hit was space
  have waits : childExecutable u tid ≠ some 4 → BlockedAt u tid p := by
    intro _ task entry wait found phase
    cases Option.some.inj (hit.symm.trans found)
    exact (unblocked entry wait phase).elim
  have contexts := congrArg KernelData.fsContexts frame.stored.fields
  have setup {j} (row : SetupRow s tid p j) : SetupRow u tid p j := by
    intro v hv
    have before_ := saved ▸ hv
    obtain ⟨table,arm,_⟩ := row v before_
    have resources := resources_of_task (u := u) (fun t (found : s.external.task? tid = some t) => by
      cases Option.some.inj (was.symm.trans found)
      exact ⟨after,hit,files,fs⟩) frame.rows.tables frame.rows.opened
      contexts table (SetupChannels.of_row row before_)
    exact ⟨resources.1,by simpa only [ArmPosition,ArmRegs.holds,InRegion,bytes] using arm,
      resources.2.cwd,resources.2.input,resources.2.output,resources.2.status,resources.2.flag⟩
  cases ph with
  | setup j => exact ⟨⟨by simpa only [Position,saved,ArmRegs.holds,InRegion,bytes] using old.1.1,waits⟩,setup old.2⟩
  | reporter j =>
    have load : ReporterLoad u tid p := by simpa only [ReporterLoad,saved,bytes] using old.2.2
    exact ⟨⟨⟨by simpa only [saved,InRegion,bytes] using old.1.1.1,load⟩,waits⟩,setup old.2.1,load⟩
  | engine => exact ⟨⟨image.trans old.2,waits⟩,image.trans old.2⟩
  | retired => cases old.2.symm.trans was
  | engineExit | reporterExit | killed | loaderDeath => cases old.2.symm.trans live

/-- Restoring a parked task preserves the tracked incarnation. With two
moving tasks their rows exhaust the domain. On an idle CPU a child that
remains off CPU keeps its own row and resources. -/
theorem track_parked_switch {h s w u d es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (machines : ∀ e ∈ h, MachineInv e.before) (past : PriorTransfers h) (old : ChildTrack rules h s)
    (switch : QuietParkedSwitch s d) (step : Engine.step P s d = .next u es) :
    ChildTrack rules (h ++ [⟨s,d,u,es⟩]) u := by
  cases switch with
  | @park fromTid toTid outgoing incoming saved different current fromTask runs toTask parked quiet groupLives =>
    obtain ⟨context,atOut,atIn⟩ := parked_switch_views mi different current fromTask runs toTask parked quiet groupLives step
    have frame := KernelFrame.schedule mi step
    apply extend (e := ⟨s,.schedule toTid,u,es⟩) old step
    · exact headerNoChild_step_of_run inv mi machines past old.1 (fun _ impossible => nomatch impossible) step
    · intro t args n _ seen
      change none = some _ at seen
      cases seen
    · intro t pre f tail p ph _ _ _ walk tracked _
      have bound := TaskBound.of_domain inv.endpoint.refined.lifetime.domain
      have actor : t = fromTid ∨ t = toTid := by
        by_cases parent : fromTid = pid1
        · exact Or.inr (Option.some.inj (tracked.symm.trans
            (bound _ _ (fun eq => different (parent.trans eq.symm)) toTask)))
        · exact Or.inl (Option.some.inj (tracked.symm.trans (bound _ _ parent fromTask)))
      have kept : Holds rules t p ph u := by
        rcases actor with rfl | rfl
        · exact switched_holds (r := ⟨false,(Machine.ThreadContext.capture s).RIP.toNat,Machine.ThreadContext.capture s⟩)
            frame walk.last fromTask atOut rfl rfl rfl
            (by simp [taskResume?,fromTask,runs,current]) (context _) (fun _ _ eq => by cases eq)
        · exact switched_holds (r := ⟨false,saved.RIP.toNat,saved⟩) frame walk.last toTask atIn rfl rfl rfl
            (by simp [taskResume?,toTask,parked]) (context _) (fun _ _ eq => by cases eq)
      refine ⟨ph,?_,kept⟩
      cases ph <;> first | exact Or.inl rfl | rfl | exact kept.2
  | @idle picked task saved idle found parked quiet groupLives =>
    obtain ⟨context,active,peers⟩ := idle_parked_views mi idle found parked quiet groupLives step
    apply extend (e := ⟨s,.schedule picked,u,es⟩) old step
    · exact headerNoChild_step_of_run inv mi machines past old.1 (fun _ impossible => nomatch impossible) step
    · intro _ _ _ _ seen
      change none = some _ at seen
      cases seen
    · intro tid _ _ _ p ph _ _ _ walk _ _
      have kept : Holds rules tid p ph u := by
        by_cases isPicked : tid = picked
        · subst tid
          exact switched_holds (r := ⟨false,saved.RIP.toNat,saved⟩) (KernelFrame.schedule mi step)
            walk.last found active rfl rfl rfl (by simp [taskResume?,found,parked]) (context _)
            (fun _ _ eq => by cases eq)
        · exact (peers tid isPicked).holds walk.last
      refine ⟨ph,?_,kept⟩
      cases ph <;> first | exact Or.inl rfl | rfl | exact kept.2

end ProvableZdr.Gate.Proof.Extra.ChildTrack
