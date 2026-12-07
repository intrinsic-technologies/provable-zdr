import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Parts

/-! # The caller of a saved read in the read site

The statement shared by the walk's control layer, which proves it (`WalkSkel.lean`), and the
phase proof, which uses it (`ReadPhase.lean`). -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup

/-- Read-section walk: a saved PID-1 `read` entry in the read site was issued from the header
loop (`0x400b79`) or the body loop (`0x400ceb`). -/
def SiteReadCaller : Prop :=
  ∀ {h s w task entry}, Invariant installed h s w → siteAt h s = .readFrame →
    s.external.task? pid1 = some task → Coverage.Carries task.phase entry →
    (Engine.syscallNumber entry.context).toNat = 0 →
    Caller h ReleasePC.headerRead ∨ Caller h ReleasePC.bodyRead

/-- The saved entry of a recorded call. -/
theorem carried_of_call {e : Edge} {c : Call} (call : e.call = some c) (pid : c.tid = pid1) :
    ∃ task entry, e.before.external.task? pid1 = some task ∧ Coverage.Carries task.phase entry ∧
      c.nr = (Engine.syscallNumber entry.context).toNat := by
  rcases Contracts.Attempt.call_cases call with ⟨a, reply, _⟩ | ⟨a, resume⟩
  · obtain ⟨ref, _, nr, _, _⟩ := Contracts.Attempt.call_reply reply call
    obtain ⟨found, phase, _⟩ := Contracts.Attempt.ref_task ref
    refine ⟨ref.task, ref.entry, ?_, .inl phase, nr⟩
    rw [← pid]
    exact found
  · obtain ⟨_, task, entry, wait, found, phase, nr, _, _⟩ := Contracts.Attempt.call_resume resume call
    refine ⟨task, entry, ?_, .inr (.inl ⟨wait, phase⟩), nr⟩
    rw [← pid]
    exact found

end ProvableZdr.Gate.Proof.Pid1Entries
