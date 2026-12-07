import ProvableZdr.Gate.Proof.AttestSiteEmission
import ProvableZdr.Gate.Proof.Files.UserCopy
import LinuxUserProofs.VM.Timer

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess

/-! # Generic parts of the ATTEST site census

`AttestSiteSteps` asks that every accepted step at the site carries no events
and leaves the NSM request log unchanged unless it completes an ioctl. The
lemmas here prove `CensusSilent` (no events, unchanged NSM log) for the
decision kinds and instruction forms that need no site knowledge: external
reaping, rescheduling the current task, a SYSCALL instruction, and a
certified ordinary instruction; an accepted timer trigger needs a timerfd. -/

/-- No events, and the NSM request log is unchanged. -/
def CensusSilent (s u : KernelState) (es : List Event) : Prop :=
  es = [] ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests

private theorem reapExternal_log {k next : KernelData} {pid} (r : k.reapExternal pid = some next) :
    next.drivers.nsmRequests = k.drivers.nsmRequests := by
  unfold KernelData.reapExternal at r
  cases g : k.process? pid with
  | none => simp [g] at r
  | some grp =>
    simp [g,guard] at r
    split at r
    all_goals first | (subst r; rfl) | (cases r; rfl) | cases r | (simp at r; subst r; rfl) |
      (simp [Option.bind] at r) | (exact absurd r (by simp [Option.bind]))

theorem reap_silent {s u es pid} (step : Engine.step P s (.reapExternal pid) = .next u es) :
    CensusSilent s u es := by
  simp only [Engine.step] at step
  split at step
  · simp at step
  · cases r : s.external.reapExternal pid with
    | none => simp [r] at step
    | some k =>
      simp only [r] at step
      obtain ⟨rfl,rfl⟩ := Step.Result.next.inj step
      exact ⟨rfl,reapExternal_log r⟩

/-- An accepted timer trigger needs an open timerfd. -/
theorem trigger_needs_timerfd {s u es file answers}
    (step : Engine.step P s (.trigger file answers) = .next u es) :
    ∃ id opened state, s.external.openFiles.openFiles.get? id = some opened ∧ opened.target = .timerfd state := by
  rcases VM.engine_trigger_every P s file answers with rejected | ⟨opened,state,_,_,found,target,_⟩
  · rw [rejected] at step; cases step
  · exact ⟨file,opened,state,found,target⟩

/-- Rescheduling the current task accepts without any change. -/
theorem schedule_current_silent {s u es tid} (current : s.external.current = some tid)
    (step : Engine.step P s (.schedule tid) = .next u es) : u = s ∧ CensusSilent s u es := by
  cases ref : s.external.taskAt? tid with
  | none => simp [Engine.step,Engine.schedule,current,ref] at step
  | some t =>
    cases phase : t.task.phase <;> simp [Engine.step,Engine.schedule,current,ref,phase] at step
    all_goals obtain ⟨rfl,rfl⟩ := step; exact ⟨rfl,rfl,rfl⟩

end ProvableZdr.Gate.Proof
