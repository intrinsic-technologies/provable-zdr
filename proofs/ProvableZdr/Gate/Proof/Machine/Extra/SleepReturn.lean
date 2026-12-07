import ProvableZdr.Gate.Proof.Machine.Extra.SleepReply
import ProvableZdr.Gate.Proof.Machine.Extra.ReturnStep
import ProvableZdr.Gate.Proof.ProcFrames
import ProvableZdr.Gate.Contracts.Cleanup.OpenEvents

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Contracts.Attempt

/-- The immediate error returns precede both clearing the restart block and
sampling the deadline. Only the two user-memory reads can request a stack retry. -/
theorem sleep_return_facts {c last : Context} {value} (args : Time.Nanosleep.Arguments)
    (ran : (Time.Nanosleep.execute args).run c = .ok (.returns value,last)) : last.kernel = c.kernel ∧ Errno.restartCode? value = none := by
  unfold Time.Nanosleep.execute at ran
  obtain ⟨clock,first,readClock,next⟩ := run_bind_ok ran
  have same := (privconst% ProvableZdr.Gate.Proof.Machine.ProcessHandlers ProvableZdr.Gate.Proof.Procs.reads_timer) _ _ readClock
  cases clock with
  | none => cases next; exact ⟨same, by decide⟩
  | some clock =>
    obtain ⟨stamp,second,readTime,rest⟩ := run_bind_ok next
    have same' := (privconst% ProvableZdr.Gate.Proof.Machine.ProcessHandlers ProvableZdr.Gate.Proof.Procs.reads_stamp) _ readTime
    cases stamp with
    | none => cases rest; exact ⟨same'.trans same, by decide⟩
    | some ts =>
      dsimp only at rest
      split at rest
      · cases rest; exact ⟨same'.trans same, by decide⟩
      obtain ⟨_,mid,_,late⟩ := run_bind_ok rest
      split at late
      · cases (block_run_frame late).1
      · obtain ⟨_,_,_,remaining⟩ := run_bind_ok late
        obtain ⟨_,_,_,blocked⟩ := run_bind_ok remaining
        cases (block_run_frame blocked).1

private theorem sleep_return_kernel {c last : Context} {value} (args : Time.Nanosleep.Arguments)
    (ran : (Time.Nanosleep.execute args).run c = .ok (.returns value,last)) : last.kernel = c.kernel :=
  (sleep_return_facts args ran).1

/-- An accepted scalar return from a handler that only requests stack growth
keeps the grown kernel through the checked KVM release. -/
theorem catalog_return_growth {k : KernelData} {nr : BitVec 64} {raw answers cpu r value} {body : RawArguments → SysM Outcome}
    (which : catalog.lookup nr = some (fun raw => growingStacks (body raw)))
    (clean : VM.NoKvm k)
    (pureReturn : ∀ {c last : Context} {v}, ((body raw) : SysM Outcome).run c = .ok (.returns v,last) →
      last.kernel = c.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) (returned : r.outcome = .returns value) :
    KernelFrame.Grows k r.kernel := by
  obtain ⟨mid,inner,_,_,release⟩ := Cleanup.OpenEvents.dispatch_outcome_release which ran
  rw [returned] at inner
  have growth : KernelFrame.Grows k mid.kernel := by
    apply KernelFrame.stack_retries (Q := fun o m => (∃ v, o = .returns v) → KernelFrame.Grows k m)
      _ inner ⟨_,rfl⟩
    rintro ctx final _ grown ok ⟨x,rfl⟩
    rw [pureReturn ok]; exact grown
  have untouched := CopyGrowth.kernel_after_growth growth
  have noKvm : VM.NoKvm mid.kernel := by rw [untouched]; exact ⟨clean.files,clean.vms⟩
  exact release noKvm ▸ growth

/-- The call census excludes clock_nanosleep for the child. Its error returns
and deadline waits therefore exhaust the reached clock_nanosleep reply edges. -/
theorem sleep_reply_step {h s u tid answers es r}
    (stop : KernelStop h s) (mi : MachineInv s) (noStart : NoStarting s.external)
    (call : KernelData.PendingSyscall s.external tid) (number : Engine.syscallNumber call.entry.context = 230)
    (ran : Syscalls.execute s.external 230 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (finish : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  have parent : tid = pid1 := by
    apply Classical.byContradiction
    intro ne
    have allowed := mi.childCalls.pending_number ne call
    rw [number] at allowed
    exact (by decide : (230 : Nat) ∉ childGateNumbers ++ Llama2c.allowedNumbers) allowed
  subst tid
  have route : catalog.lookup 230 = some (fun raw => growingStacks (Time.Nanosleep.execute
      (Time.Nanosleep.Arguments.decode raw))) := rfl
  obtain ⟨last,body,_,_,_⟩ := Cleanup.OpenEvents.dispatch_outcome_release route ran
  have shape : (∃ v, r.outcome = .returns v) ∨ r.outcome = .blocked := by
    apply KernelFrame.stack_retries (Q := fun out _ => (∃ v, out = .returns v) ∨ out = .blocked) _ body
    intro ctx last out _ run
    exact (privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.sleep_outcomes) _ run
  rcases shape with ⟨v,returned⟩ | blocked
  · have growth := catalog_return_growth route mi.pid1.noKvm (fun run => sleep_return_kernel _ run) ran returned
    exact return_grown_step stop mi noStart call returned growth ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ finish
  · exact blocked_sleep_reply_step stop mi call number ran blocked finish

end ProvableZdr.Gate.Proof.Extra.KernelStop
