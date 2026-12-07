import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeCatalog
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeWait4
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4Status
import ProvableZdr.Gate.Proof.Machine.Extra.WaitPages
import ProvableZdr.Gate.Proof.Pid1Prov.Wait4Selector

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Contracts.Attempt

private theorem exactWaitStop {h s w child addr} (inv : Invariant installed h s w)
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external pid1)
    (notInit : child.toProcessId ≠ ProcessId.namespaceInit)
    {k answers cpu why} (grow : KernelFrame.Grows s.external k)
    (ran : (Wait4.resume (.pid child) addr 0).run ⟨k,answers,[],some [],cpu⟩ = .error why) :
    CopyStop k why ∧ (∀ sid start count left, why = .input (.grewStack sid start count left) → answers ≠ []) := by
  obtain ⟨selected,found,phase⟩ := pendingSyscall_lookup call
  have cur := grow.quiet.current.trans selected
  have row : k.task? pid1 = some call.task := by
    simpa only [KernelData.task?,grow.quiet.tasks] using found
  let c : Context := ⟨k,answers,[],some [],cpu⟩
  have current : c.kernel.currentTask? = some call.task := by
    simp [c,KernelData.currentTask?,cur,row]
  cases group : k.process? child.toProcessId with
  | none =>
    have empty := waitResumeNoChildren (.pid child) addr 0 current (by simp [c,group])
    cases empty.symm.trans ran
  | some proc =>
    obtain ⟨_,facts⟩ := mi.procs
    have before : s.external.process? child.toProcessId = some proc :=
      (congrArg (fun u => u.process? child.toProcessId) (CopyGrowth.kernel_after_growth grow)).symm.trans group
    have parent := facts.parents _ _ before notInit
    cases dead : proc.exitStatus with
    | none =>
      have live := TwoProcessFrame.wait_live k pid1 child call.task call.entry proc addr 0 cur row phase
        group parent dead answers cpu (some [])
      cases live.symm.trans ran
    | some code =>
      have eq : ({k with current := some pid1}.setTask pid1 {call.task with phase := .syscall call.entry}) = k := by
        rw [← phase, ← cur]
        exact setTask_of_found row
      have active := zombie_scan (why := why) (k := k) (task := call.task) (entry := call.entry) c
        (inv.endpoint.refined.machine.images.taskSpace call.task found) group parent dead
        (by simp [c]) (growth_no_past_end inv grow addr.toNat 4)
      apply active
      simpa only [eq] using ran

theorem wait4Stopped : Stopped 61 := by
  intro h s w tid answers stop inv src call pending turn number ran
  obtain rfl := pid1_of_reply_number src.machine turn call.selected call (by rw [number]; decide)
  obtain ⟨selected,found,phase⟩ := pendingSyscall_lookup call
  let raw := Engine.syscallArguments call.entry.context
  let child : Tid := ⟨raw.arg1.toNat⟩
  have bounds := wait4_saved_arguments inv src.machine
    (fun _ _ _ eq => ⟨(src.past eq).1.1,(src.past eq).1.2.liveFrames,(src.past eq).1.2.stack.toSS⟩)
    src.extra.transfers ⟨_,found,.inl phase⟩ number
    (fun args => 1 < args.arg1.toNat ∧ args.arg1.toNat < pidMaxLimit)
    (fun prior past archive machines on pc _ => (privconst% ProvableZdr.Gate.Proof.Pid1Prov.Wait4Selector
      ProvableZdr.Gate.Proof.Pid1Prov.Wait4Selector.selector) prior past archive machines on pc)
  change 1 < child.val ∧ child.val < pidMaxLimit at bounds
  obtain ⟨_,_,regs⟩ := src.machine.pid1Ctx.pending found phase
  obtain ⟨opts,usage⟩ := regs.1.wait (by rw [number]; rfl)
  have exactPid := wait4_execute_pid raw bounds.2 (by simp [child]) opts (by omega)
  change raw.arg4 = 0 at usage
  rw [usage] at exactPid
  have ne : child.toProcessId ≠ ProcessId.namespaceInit := fun eq => by
    have one : child.val = 1 := congrArg ProcessId.val eq
    omega
  apply catalogStopped (show catalog.lookup (61 : BitVec 64) =
    some (fun r => growingStacks (Wait4.execute r)) from rfl) _ _ ran
  · intro why fail
    change (growingStacks (Wait4.execute raw)).run _ = .error why at fail
    rw [exactPid] at fail
    apply retry_stop _ _ fail
    · intro k packet why grown body
      exact (exactWaitStop inv src.machine call ne grown body).1.quiet
    · intro k packet sid start count left grown body
      obtain ⟨copy,packet⟩ := exactWaitStop inv src.machine call ne grown body
      exact ⟨packet _ _ _ _ rfl,copy.upper _ _ _ _ rfl⟩
  · intro v last accepted
    have frame := KernelFrame.stack_retries (Q := fun out k =>
      (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeWait4
        ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.WaitRow) call.task call.entry out k)
      (ctx := (⟨s.external,answers,[],none,Engine.cpuInfo P⟩ : Context)) (body := Wait4.execute raw) (last := last)
      (v := .returns v) (fun {c u value} grown body => by
        change KernelFrame.Grows s.external c.kernel at grown
        have row : c.kernel.task? pid1 = some call.task := by simpa only [KernelData.task?,grown.quiet.tasks] using found
        have clean : VM.NoKvm c.kernel := by
          rw [CopyGrowth.kernel_after_growth grown]
          exact ⟨src.machine.pid1.noKvm.files,src.machine.pid1.noKvm.vms⟩
        exact (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeWait4
          ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.waitRow) (grown.quiet.current.trans selected) row phase clean body)
      accepted
    obtain ⟨sel,clean,row⟩ := frame
    exact ⟨clean,by simp [KernelData.currentTask?,sel,row]⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
