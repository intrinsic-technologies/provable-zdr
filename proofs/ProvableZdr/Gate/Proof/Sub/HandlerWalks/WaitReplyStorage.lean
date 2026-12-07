import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WaitHandlerStorage
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.CopyReply

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Contracts Receive
open Pid1OpenSites.Launch Census.Prov CallSetup

/-- The wait4 reply may update four bytes in the BSS status slot and reap its child. -/
theorem wait_reply_layout {h s w u es c a} (inv : Invariant installed h s w) (mi : MachineInv s)
    (site : siteAt h s = .launch) (step : Engine.step P s (.reply a) = .next u es)
    (call : (Edge.mk s (.reply a) u es).call = some c) (who : c.tid = pid1) (nr : c.nr = 61)
    (wait : WaitSite) (archive : FrameArchive h) (past : PriorTransfers h) :
    Control.ImageLayout (h ++ [⟨s,.reply a,u,es⟩]) u ∧ Control.PrivateBacking u ∧ Control.PrivateWrites u.external := by
  obtain ⟨p,hit,num,args,_⟩ := Attempt.call_reply rfl call
  revert p hit num args
  rw [who]
  intro p hit num _
  obtain ⟨found,phase,selected⟩ := Attempt.ref_task p
  have op := num.symm.trans nr
  have saved : SavedCall h s p.task p.entry 61 := ⟨site,found,.inl phase,op⟩
  obtain ⟨i,q,tid,active,child,arg1,arg3⟩ := wait inv saved
  have limits := (inv.endpoint.refined.attempts.processes i q active.2).child tid child
  obtain ⟨_,_,row,_,_⟩ := mi.pid1Ctx.pending found phase
  have arg4 := (row.wait op).2
  have decode := Attempt.wait4_execute_pid _ limits.2.1 arg1 arg3 (Nat.zero_lt_of_lt limits.1)
  rw [arg4] at decode
  have span := wait_status_address inv mi saved archive past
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

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
