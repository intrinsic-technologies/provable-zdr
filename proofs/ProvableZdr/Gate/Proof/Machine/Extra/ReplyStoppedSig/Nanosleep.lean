import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.SleepPacket
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeCatalog
import ProvableZdr.Gate.Proof.Machine.Extra.SleepReturn

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls

theorem nanosleepStopped : Stopped 230 := by
  intro h s w tid answers why inv src call _ _ number ran
  obtain ⟨rfl,clock⟩ := nanosleepClock inv src call number
  let raw := Engine.syscallArguments call.entry.context
  let body := Time.Nanosleep.execute (Time.Nanosleep.Arguments.decode raw)
  let ctx : Context := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩
  obtain ⟨cur,found,_⟩ := pendingSyscall_lookup call
  obtain ⟨_,_,_,sp,_,vm,_⟩ := inv.endpoint.refined.machine.images.source
  have space : s.external.currentSpace?.isSome := by
    simp [KernelData.currentSpace?,KernelData.currentTask?,cur,found,
      inv.endpoint.refined.machine.images.taskSpace _ found,vm]
  have route : catalog.lookup 230 = some (fun a => growingStacks (Time.Nanosleep.execute (.decode a))) := rfl
  apply catalogStopped route _ _ ran
  · intro err bad
    change (growingStacks body).run ctx = .error err at bad
    cases actual : body.run {ctx with failedGrowths := some []} with
    | ok pair =>
      have wrapped := VM.growingStacks_run_ok body ctx pair.2 pair.1 actual
      rw [wrapped] at bad
      cases bad
    | error e =>
      rcases nanosleepPacket call clock space (nanosleepReadAccess inv src call number)
        (c := {ctx with failedGrowths := some []}) rfl actual with rfl | rfl <;>
        rw [VM.growingStacks_run_refused body ctx _ (by intro a b c d eq; cases eq) actual] at bad <;>
        cases bad <;> exact .input _
  · intro value last ok
    change (growingStacks body).run ctx = .ok (.returns value,last) at ok
    apply KernelFrame.stack_retries (Q := fun out k => (∃ v, out = .returns v) →
      VM.NoKvm k ∧ k.currentTask?.isSome) _ ok ⟨_,rfl⟩
    rintro c final out growth bodyOk ⟨v,rfl⟩
    rw [(sleep_return_facts _ bodyOk).1, CopyGrowth.kernel_after_growth growth]
    exact ⟨⟨src.machine.pid1.noKvm.files,src.machine.pid1.noKvm.vms⟩,
      by change s.external.currentTask?.isSome; simp [KernelData.currentTask?,cur,found]⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
