import ProvableZdr.Gate.Contracts.Cleanup.CallTrace
import ProvableZdr.Gate.Contracts.Cleanup.OpenNsm
import ProvableZdr.Gate.Contracts.Cleanup.OpenSilence

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs

local macro "bootCaller" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Gate.Proof.Files.Caller `ProvableZdr.Gate.Proof.Files.boot_user))

/-- The value used by the monitor is the physical handler return, including
after rseq. A nonnegative observed return leaves inode 7 empty. -/
theorem truncate_reply_observed {h s w u answers es c} (inv : Invariant installed h s w)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 2)
    (request : (Open.Arguments.decode c.args).toRequest = truncateRequest) :
    ∃ n, c.result = some n ∧ es = [] ∧ (0 ≤ n →
      (∀ md, s.external.fileSystem.metadata.get? 7 = some md → ModelContentsPresent s.external) →
      ∃ pages, u.external.fileSystem.contents.get? 7 = some (.known 0 pages)) := by
  have hist : h ≠ [] := by
    cases inv.reached with
    | boot ok load =>
      obtain ⟨cur,absent,_⟩ := bootCaller load
      have no : s.external.pendingSyscall? pid1 = none := Option.isNone_iff_eq_none.mp absent
      simp [Edge.call,cur,no] at seen
    | snoc => simp
  obtain ⟨res,v,last,dispatch,out,body⟩ := truncate_dispatch_first_attempt inv step seen pid nr request
  have silent := truncate_reply_events inv step seen pid nr request body
  obtain ⟨got,actual,run⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step seen pid
  rw [nr] at actual
  cases Except.ok.inj (dispatch.symm.trans actual)
  have tasks := (Files.open_dispatch_tables dispatch).1
  obtain ⟨ph,rax,_,_⟩ := completed_reply_value out (fun _ found =>
    inv.endpoint.pid1Quiet.not_pending (by simpa only [KernelData.task?,tasks] using found)) run
  exact ⟨v.toInt,observed_completed_result seen (pid ▸ ph) rax,silent,
    fun pos present => truncate_reply_empty inv hist step seen pid nr request present body pos⟩

/-- The physical reply supplies the release's trace, plan and NSM projections
even on error, without a preexisting contents entry. -/
theorem truncate_reply_trace {h s w u answers es c} (inv : Invariant installed h s w)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 2)
    (request : (Open.Arguments.decode c.args).toRequest = truncateRequest) :
    CleanupCallTrace h w ⟨s,.reply answers,u,es⟩ := by
  obtain ⟨_,_,silent,_⟩ := truncate_reply_observed inv step seen pid nr request
  exact cleanup_call_trace inv seen (by simp [nr]) (by rw [silent]; rfl) (OpenLog.open_reply_nsm inv step seen pid nr)

/-- Feed the concrete open into either end of the retry monitor. The errno,
the pathname, and the contents check come from the selected engine edge. -/
theorem truncate_reply_observation {h s w u answers es c} (inv : Invariant installed h s w)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 2)
    (ptr : c.args.arg1 = 0x4070ef) (flags : c.args.arg2 = 0x80201)
    (request : (Open.Arguments.decode c.args).toRequest = truncateRequest)
    (present : ∀ n, c.result = some n → 0 ≤ n →
      ∀ md, s.external.fileSystem.metadata.get? 7 = some md → ModelContentsPresent s.external) :
    let e := Edge.mk s (.reply answers) u es
    RetryObservation .truncating e .paused [.wipe,.pause] ∨
      RetryObservation .truncating e .retryTruncate [.sleepFor 1000] := by
  have log := OpenLog.open_reply_nsm inv step seen pid nr
  obtain ⟨n,result,events,zero⟩ := truncate_reply_observed inv step seen pid nr request
  have silent : es.filterMap installed.vsock.output = [] := by rw [events]; rfl
  have contents := present n result
  obtain ⟨tid,number,args,ret⟩ := c
  dsimp only at *
  subst tid number ret
  obtain ⟨t,task,_⟩ := inv.endpoint.pid1Process.task
  have name := truncate_path_memory inv.endpoint.refined.machine.images (Option.isSome_of_eq_some task)
  have addr : args.arg1.toNat = 0x4070ef := by rw [ptr]; rfl
  rw [←addr] at name
  by_cases enoent : n = -2
  · exact .inl (.finished silent log seen flags name (.inl enoent))
  · by_cases pos : 0 ≤ n
    · exact .inl (.finished silent log seen flags name (.inr ⟨pos,zero pos (contents pos)⟩))
    · exact .inr (.failed silent log seen flags name (by omega) enoent)

end ProvableZdr.Gate.Proof.Cleanup
