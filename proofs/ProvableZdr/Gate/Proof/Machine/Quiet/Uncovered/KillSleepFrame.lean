import ProvableZdr.Gate.Contracts.Reply.SleepEvents
import ProvableZdr.Gate.Proof.Sub.SealSite.SleepResult

namespace ProvableZdr.Gate.Proof.QuietRest.ParentKill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Contracts.Attempt Extra.KernelStop

/-- A clock sleep can edit time, task state and stack storage. The NSM log is
outside those edits, including the final syscall completion. -/
theorem sleep_reply_silent {h s w u es c answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (called : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 230) :
    es.filterMap installed.vsock.output = [] ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
  have packet := call_reply rfl called
  rw [pid] at packet
  obtain ⟨p,pending,num,_,_⟩ := packet
  obtain ⟨r,ran,done_⟩ := reply_exec pending (mi.seccomp _ _ (ref_task p).1) step
  have stored := KernelFrame.handler_storage_all mi p pending ran done_
  rw [BitVec.eq_of_toNat_eq (num.symm.trans nr) (y := (230 : BitVec 64))] at ran
  have ev := Contracts.Reply.sleep_reply_events inv ran done_
  refine ⟨by rw [ev]; rfl,(congrArg (fun k : KernelData => k.drivers.nsmRequests) stored.fields).trans ?_⟩
  let raw := Engine.syscallArguments p.entry.context
  have route : catalog.lookup 230 = some (fun raw => growingStacks (Time.Nanosleep.execute (.decode raw))) := rfl
  obtain ⟨last,inner,_,_,release⟩ := Cleanup.OpenEvents.dispatch_outcome_release route ran
  have facts : last.kernel.drivers.nsmRequests = s.external.drivers.nsmRequests ∧ VM.NoKvm last.kernel := by
    apply KernelFrame.stack_retries (ctx := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩)
      (body := Time.Nanosleep.execute (.decode raw))
      (Q := fun _ k => k.drivers.nsmRequests = s.external.drivers.nsmRequests ∧ VM.NoKvm k) _ inner
    intro ctx final out growth exec
    have keep := sleep_body_memory _ exec
    have eq := CopyGrowth.kernel_after_growth growth
    have logs := congrArg (fun k : KernelData => k.drivers.nsmRequests) keep
    change final.kernel.drivers.nsmRequests = ctx.kernel.drivers.nsmRequests at logs
    have files := congrArg KernelData.openFiles keep
    change final.kernel.openFiles = ctx.kernel.openFiles at files
    have kvm := congrArg (fun k : KernelData => k.drivers.kvm) keep
    change final.kernel.drivers.kvm = ctx.kernel.drivers.kvm at kvm
    rw [eq] at logs files kvm
    exact ⟨logs,fun id f hit => inv.endpoint.noKvm.files id f (files ▸ hit),kvm ▸ inv.endpoint.noKvm.vms⟩
  rw [release facts.2]
  exact facts.1

end ProvableZdr.Gate.Proof.QuietRest.ParentKill
