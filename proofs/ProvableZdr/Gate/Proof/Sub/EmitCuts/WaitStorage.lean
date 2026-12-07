/- Adapted from HandlerWalks.WaitReplyStorage and HandlerWalks.WaitRetryStorage.
Both handlers use the same status slot and copy frame at the cleanup site. -/
import ProvableZdr.Gate.Proof.Sub.EmitCuts.WaitOperands
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WaitReplyStorage
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WaitRetryStorage

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Contracts Receive
open Pid1OpenSites.Launch Census.Prov CallSetup Extra.KernelStop HandlerWalks

/-- The wait4 reply may update four bytes in the BSS status slot and reap its child. -/
private theorem reply_layout {h s w u es c a} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply a) = .next u es)
    (call : (Edge.mk s (.reply a) u es).call = some c) (who : c.tid = pid1) (nr : c.nr = 61) :
    Control.ImageLayout (h ++ [⟨s,.reply a,u,es⟩]) u ∧ Control.PrivateBacking u ∧ Control.PrivateWrites u.external := by
  obtain ⟨p,hit,num,args,_⟩ := Attempt.call_reply rfl call
  revert p hit num args
  rw [who]
  intro p hit num _
  obtain ⟨found,phase,selected⟩ := Attempt.ref_task p
  have op := num.symm.trans nr
  obtain ⟨i,q,tid,active,child,arg1,arg3⟩ := waitOperands inv mi found (.inl phase) op
  have limits := (inv.endpoint.refined.attempts.processes i q active.2).child tid child
  obtain ⟨_,_,row,_,_⟩ := mi.pid1Ctx.pending found phase
  have arg4 := (row.wait op).2
  have decode := Attempt.wait4_execute_pid _ limits.2.1 arg1 arg3 (Nat.zero_lt_of_lt limits.1)
  rw [arg4] at decode
  have span := waitStatusBound inv mi found (.inl phase) op
  obtain ⟨r,dispatch,finish⟩ := launch_reply_dispatch inv hit step
  rw [BitVec.eq_of_toNat_eq op (y := (61 : BitVec 64))] at dispatch
  obtain ⟨handled,normal⟩ := Handlers.wait4 dispatch
  apply copy_layout_of_reply inv mi finish handled normal
  obtain ⟨last,wrapped,_,_,release⟩ := Cleanup.OpenEvents.dispatch_outcome_release Attempt.catalog_wait4 dispatch
  try dsimp only at wrapped
  rw [decode] at wrapped
  let start : Context := ⟨s.external,a,[],none,Engine.cpuInfo P⟩
  have core := wait_native_copy (c := {start with failedGrowths := some []}) (BssSpaceReady.of_inv inv selected)
    found phase (.pid tid) _ span
  obtain ⟨mid,actual,same⟩ := first_run_of_no_growth (c := start) (fun _ _ _ _ => core.no_growth) wrapped
  obtain ⟨_,files,devices,_⟩ := Attempt.wait_run_frame actual
  have clean : VM.NoKvm mid.kernel := ⟨fun id f opened => inv.endpoint.noKvm.files id f (files ▸ opened),
    devices ▸ inv.endpoint.noKvm.vms⟩
  rw [release (same ▸ clean),same]
  exact core.ok actual

/-- A wait retry leaves memory unchanged for ECHILD and for a live child. A reaping
retry copies the status into the same four-byte BSS slot as the initial reply. -/
private theorem retry_layout {h s w u es a task en wait} (inv : Invariant installed h s w)
    (mi : MachineInv s) (stop : Extra.KernelStop h s)
    (step : Engine.step P s (.resume pid1 a) = .next u es) (found : s.external.task? pid1 = some task)
    (phase : task.phase = .blocked en wait) (nr : (Engine.syscallNumber en.context).toNat = 61) :
    Control.ImageLayout (h ++ [⟨s,.resume pid1 a,u,es⟩]) u ∧ Control.PrivateBacking u ∧ Control.PrivateWrites u.external := by
  have span := waitStatusBound inv mi found (.inr ⟨wait,phase⟩) nr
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
      apply (privconst% ProvableZdr.Gate.Proof.Sub.HandlerWalks.WaitRetryStorage ProvableZdr.Gate.Proof.Sub.HandlerWalks.scan_memory) step (empty_scan_run found phase off normal inv.endpoint.noKvm ?_)
      simp [show (({s.external with current := some pid1}).setTask pid1
        {task with phase := .syscall en}).process? child.toProcessId = none from group]
    | some p =>
      by_cases init : child.toProcessId = .namespaceInit
      · have orphan := facts.initParent p (init ▸ group)
        apply (privconst% ProvableZdr.Gate.Proof.Sub.HandlerWalks.WaitRetryStorage ProvableZdr.Gate.Proof.Sub.HandlerWalks.scan_memory) step (empty_scan_run found phase off normal inv.endpoint.noKvm ?_)
        simp [show (({s.external with current := some pid1}).setTask pid1
          {task with phase := .syscall en}).process? child.toProcessId = some p from group,KernelData.parentProcess?,orphan]
      · have parent := facts.parents _ _ group init
        cases status : p.exitStatus with
        | none => exact (privconst% ProvableZdr.Gate.Proof.Sub.HandlerWalks.WaitRetryStorage ProvableZdr.Gate.Proof.Sub.HandlerWalks.scan_memory) step (live_scan_run found phase off quiet group parent status normal)
        | some code => exact (privconst% ProvableZdr.Gate.Proof.Sub.HandlerWalks.WaitRetryStorage ProvableZdr.Gate.Proof.Sub.HandlerWalks.zombie_memory) inv step found phase off normal small group parent status (ptr ▸ span)
  · exact (privconst% ProvableZdr.Gate.Proof.Sub.HandlerWalks.WaitRetryStorage ProvableZdr.Gate.Proof.Sub.HandlerWalks.scan_memory) step (empty_scan_run found phase off normal inv.endpoint.noKvm (by rfl))

/-- A PID-1 wait, including a blocked entry resumed on the child, keeps the
parent image, its private backing pages and its write permissions. -/
theorem waitStorage {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (call : (Edge.mk s d u es).call = some c)
    (who : c.tid = pid1) (nr : c.nr = 61) :
    Control.ImageLayout (h ++ [⟨s,d,u,es⟩]) u ∧ Control.PrivateBacking u ∧
      Control.PrivateWrites u.external := by
  rcases Attempt.call_cases call with ⟨a, dec, _⟩ | ⟨a, dec⟩
  · change d = .reply a at dec
    subst d
    exact reply_layout inv mi step call who nr
  · change d = .resume c.tid a at dec
    rw [who] at dec
    subst d
    obtain ⟨_,t,en,wait,found,phase,num,_,_⟩ := Attempt.call_resume (e := ⟨s,.resume pid1 a,u,es⟩) rfl call
    exact retry_layout inv mi inv.sourceFacts.extra.stop step (who ▸ found) phase (num.symm.trans nr)

end ProvableZdr.Gate.Proof.Sub.EmitCuts
