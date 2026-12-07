import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WaitHandlerStorage
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ResumeCopy
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.QuietResume

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Contracts Receive
open Pid1OpenSites.Launch Census.Prov CallSetup Extra.KernelStop

private theorem scan_memory {s u : KernelState} {a es task entry phase}
    (step : Engine.step P s (.resume pid1 a) = .next u es)
    (scan : (Syscalls.resume pid1).run ⟨s.external,a,[],none,Engine.cpuInfo P⟩ =
      .ok (0,⟨scanKernel s.external task entry phase,a,[],none,Engine.cpuInfo P⟩)) :
    CopyMemory s.external u.external := by
  obtain ⟨r,raw,rfl⟩ := Resume.resume_cases step
  simp only [Syscalls.run,runOutcome,StateT.run_map,scan] at raw
  dsimp only [bind,Except.bind,Functor.map,Except.map] at raw
  cases a <;> cases raw
  exact CopyMemory.same rfl rfl rfl

private theorem zombie_memory {h s w u es a task en child addr proc status}
    (inv : Invariant installed h s w) (step : Engine.step P s (.resume pid1 a) = .next u es)
    (found : s.external.task? pid1 = some task) (blocked : task.phase = .blocked en (.child (.pid child) addr 0))
    (off : s.external.current ≠ some pid1) (normal : a.head? ≠ some .interrupt)
    (small : child.val < pidMaxLimit) (group : s.external.process? child.toProcessId = some proc)
    (parent : proc.parentThread = some pid1) (dead : proc.exitStatus = some status) (span : StatusInBss addr) :
    CopyMemory s.external u.external := by
  let caller := {task with phase := Task.Phase.syscall en}
  let k := Resume.started s.external pid1 task en
  have row : k.task? pid1 = some caller := by simp [k,caller,Resume.started,task?_setTask]
  have ready : BssSpaceReady k := BssSpaceReady.of_resumeKernel inv rfl rfl
    (inv.endpoint.refined.machine.images.taskSpace _ found)
  let ctx : Context := ⟨s.external,a,[],some [],Engine.cpuInfo P⟩
  have check (c : Context) (start : c.kernel = k) := wait_native_copy (c := c)
    (start ▸ ready) (start ▸ row) (by rfl : caller.phase = .syscall en) (.pid child) _ span
  obtain ⟨r,run,eq⟩ := Resume.resume_cases step
  subst u
  obtain ⟨last,v,took,sweep⟩ := resume_first_attempt (fun i st n rem failed =>
    (check {ctx with kernel := k} rfl).no_growth
      (zombie_retry_body ctx rfl found blocked off normal inv.endpoint.noKvm small group parent dead failed)) run
  obtain @⟨start,mid,out,committed,events,kernel,_,body,record,release,_⟩ :=
    regular_trace (ctx := ctx) found blocked off (inv.endpoint.pid1Quiet.not_pending found) rfl trivial
      (fun ran => wait_resume_shape _ _ _ ran) took
  have copied := (check start kernel).ok body
  have initial : CopyMemory s.external start.kernel := by rw [kernel]; exact .same rfl rfl rfl
  obtain ⟨_,files,devices,_⟩ := Attempt.wait_run_frame body
  have clean : VM.NoKvm mid.kernel := by
    apply Attempt.noKvm_of_tables inv.endpoint.noKvm
    · rw [files,kernel]; rfl
    · rw [devices,kernel]; rfl
  let final := {committed with current := Resume.restoredSelection s.external committed out}
  have same : last.kernel = final := (Prod.mk.inj (Except.ok.inj release)).1.symm
  have finalClean : VM.NoKvm final := by cases record <;> exact ⟨clean.files,clean.vms⟩
  have kept : CopyMemory mid.kernel final := by cases record <;> exact .same rfl rfl rfl
  change CopyMemory s.external r.kernel
  rw [sweep (same ▸ finalClean),same]
  exact (initial.trans copied).trans kept

/-- A wait retry leaves memory unchanged for ECHILD and for a live child. A reaping
retry copies the status into the same four-byte BSS slot as the initial reply. -/
theorem wait_retry_layout {h s w u es a task en wait} (inv : Invariant installed h s w)
    (mi : MachineInv s) (stop : Extra.KernelStop h s)
    (step : Engine.step P s (.resume pid1 a) = .next u es) (found : s.external.task? pid1 = some task)
    (phase : task.phase = .blocked en wait) (nr : (Engine.syscallNumber en.context).toNat = 61)
    (site : siteAt h s = .launch) (archive : FrameArchive h) (past : PriorTransfers h) :
    Control.ImageLayout (h ++ [⟨s,.resume pid1 a,u,es⟩]) u ∧ Control.PrivateBacking u ∧ Control.PrivateWrites u.external := by
  have saved : SavedCall h s task en 61 := ⟨site,found,.inr ⟨wait,phase⟩,nr⟩
  have span := wait_status_address inv mi saved archive past
  obtain ⟨target,addr,usage,rfl⟩ := (stop.pid1WaitArgs found phase).wait4 (BitVec.eq_of_toNat_eq nr)
  have args := (stop.blocked _ _ _ _ found phase (.inl rfl)).1
  obtain ⟨_,_,ptr,_,rfl,_,child,_,small,_,rfl | rfl⟩ := args
  all_goals
    apply CopyMemory.layout (e := ⟨s,.resume pid1 a,u,es⟩) inv _ (resume_home inv mi step)
    obtain ⟨_,facts⟩ := mi.procs
    have off := Procs.blocked_off_current facts.tasks found phase
    have quiet := inv.endpoint.pid1Quiet.not_pending found
    have normal : a.head? ≠ some .interrupt := by
      intro head
      obtain ⟨rest,rfl⟩ := List.head?_eq_some_iff.mp head
      have reject := quiet_interruptible_resume_reject rest found phase off quiet (by rfl)
      rw [reject] at step; contradiction
  · cases group : s.external.process? child.toProcessId with
    | none =>
      apply scan_memory step (empty_scan_run found phase off normal inv.endpoint.noKvm ?_)
      simp [show (({s.external with current := some pid1}).setTask pid1
        {task with phase := .syscall en}).process? child.toProcessId = none from group]
    | some p =>
      by_cases init : child.toProcessId = .namespaceInit
      · have orphan := facts.initParent p (init ▸ group)
        apply scan_memory step (empty_scan_run found phase off normal inv.endpoint.noKvm ?_)
        simp [show (({s.external with current := some pid1}).setTask pid1
          {task with phase := .syscall en}).process? child.toProcessId = some p from group,KernelData.parentProcess?,orphan]
      · have parent := facts.parents _ _ group init
        cases status : p.exitStatus with
        | none => exact scan_memory step (live_scan_run found phase off quiet group parent status normal)
        | some code => exact zombie_memory inv step found phase off normal small group parent status (ptr ▸ span)
  · exact scan_memory step (empty_scan_run found phase off normal inv.endpoint.noKvm (by rfl))

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
