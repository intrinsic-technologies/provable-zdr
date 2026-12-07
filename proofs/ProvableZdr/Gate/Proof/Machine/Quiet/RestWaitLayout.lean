import ProvableZdr.Gate.Proof.Machine.Quiet.RestRetryLayout
import ProvableZdr.Gate.Proof.Machine.Quiet.RestWaitStorage

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

private theorem wait_trace {k u task en target addr usage} (pk : PrefixData k) (found : k.task? pid1 = some task)
    (trace : Resume.RetryTrace k u pid1 task en (.child target addr usage)) : ImageStorage k u := by
  obtain @⟨op,c,mid,out,committed,es,chosen,initial,ran,record,release⟩ := trace
  have inner : ImageStorage k mid.kernel := by
    have begin_ : ImageStorage k c.kernel := by rw [initial]; exact .same rfl rfl
    cases chosen with
    | interrupt chosen =>
      change some (pure (.returns Errno.ERESTARTSYS.result) : SysM Outcome) = some op at chosen
      cases Option.some.inj chosen
      cases ran
      exact begin_
    | signal chosen => cases chosen
    | retry chosen =>
      have eq : op = Wait4.resume target addr usage := by cases chosen; rfl
      rw [eq] at ran
      have ready := ((privconst% ProvableZdr.Gate.Proof.Machine.PrefixResume
        ProvableZdr.Gate.Proof.PrefixResume.started_avoid) (entry := en) (fun _ => True) found).1.prefixData pk
      have atStart : PrefixData c.kernel := initial ▸ ready
      have on : c.kernel.current = some pid1 := by rw [initial]; rfl
      exact begin_.trans (wait_scan_storage (OutputStorage.start atStart on) ran).1
  -- The checked release (`LinuxLemmas/Close`) folds over the wait's release order, which is empty for
  -- a child wait; its events are `releaseOutputs`, so only the kernel is read off the fold
  try dsimp only at release
  obtain ⟨fold, -⟩ := KernelData.releaseOpenFilesChecked_ok release
  change Except.ok _ = Except.ok u at fold
  obtain rfl := Except.ok.inj fold
  cases record <;> exact inner.trans (.same rfl rfl)

/-- Both wait4 entry points may reap a child and write a status or rusage
record. The scan, the retry driver and the final task update preserve the image. -/
theorem wait_layout {h s w d u es c} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (target : MachineInv u) (step : Engine.step P s d = .next u es)
    (seen : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 61) :
    ReturnLayout h ⟨s,d,u,es⟩ := by
  rcases Contracts.Attempt.call_cases seen with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · change d = .reply a at dec
    subst d
    obtain ⟨ref,_,_,_,_⟩ := Contracts.Attempt.call_reply rfl seen
    apply reply_layout_of_storage inv src target step seen pid
    intro r ran
    rw [nr] at ran
    exact wait_reply_storage (src.extra.prefixData src.machine) (pid ▸ ref.selected) ran
  · change d = .resume c.tid a at dec
    rw [pid] at dec
    subst d
    obtain ⟨_,task,en,reason,found,phase,num,_⟩ := Contracts.Attempt.call_resume rfl seen
    obtain ⟨child,addr,usage,rfl⟩ := (src.extra.stop.pid1WaitArgs found phase).wait4
      (BitVec.eq_of_toNat_eq (num.symm.trans nr))
    exact retry_layout inv src target step found phase fun data row taken => wait_trace data row taken

end ProvableZdr.Gate.Proof.QuietRest
