import ProvableZdr.Gate.Proof.Machine.EngineForkHistory
import ProvableZdr.Gate.Contracts.Reply.LoadKey

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedModelProof
open Spec Spec.Gate LinuxUser Contracts.Attempt

/-! Copy of the successful-fork monitor split in EngineForkHistory, retaining the
post-fork session phase for the checkpoint account. -/

set_option quotPrecheck false
local notation "RequestStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.requestStep
local notation "Advance" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Reading" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading

private theorem forkRequestPhase {a : Monitor} {q : Spec.Gate.Attempt}
    (e : Edge) (args : Syscalls.RawArguments) {n : Int} (positive : 0 < n) :
    let b := RequestStep a q e ⟨pid1,57,args,some n⟩ n
    b.valid = true → ∃ keys i, Contracts.Reply.cls b.session.phase = .serving keys i := by
  dsimp only
  rw [requestStep_def]
  dsimp only [Id.run,pure,bind]
  split <;> try (intro h; contradiction)
  split <;> try (intro h; contradiction)
  split <;> try (intro h; contradiction)
  intro _
  rename_i keys idx killAt replyAt forkPhase _ _
  have next : (step a.session (.forkResult true)).phase = .waitingToKill keys idx killAt replyAt := by
    rw [step_eq_advance]
    · rw [advance_def]; simp [forkPhase]; rfl
    · rw [advance_def]; simp [forkPhase]; rfl
  refine ⟨keys,idx,?_⟩
  rw [feed_def]
  simp [Id.run,pure,positive,modifyAttempt_session,forkPhase,next]
  rfl

theorem observedForkPhase (m : Model) (a : Monitor) (e : Edge) {args n}
    (fork : e.call = some ⟨pid1,57,args,some n⟩) (positive : 0 < n) :
    (observe m a e).valid = true → ∃ keys i, Contracts.Reply.cls (observe m a e).session.phase = .serving keys i := by
  unfold observe
  dsimp only [Id.run,pure,bind]
  rw [fork]
  generalize output : forIn (m := Id) (e.events.filterMap m.vsock.output) a _ = b
  let reqs := (m.nsm.observe e).1
  let replies := (m.nsm.observe e).2
  by_cases queries : (!reqs.isEmpty) = true
  all_goals first | rw [ite_eq_left queries] | rw [ite_eq_right queries]
  all_goals
    generalize nsm : forIn (m := Id) replies _ _ = next
    clear nsm output
    cases active : next.active with
    | none => simp
    | some i =>
      cases attempt : next.attempts[i]? with
      | none => simp [attempt]
      | some q =>
        cases next.session.phase <;> simp [attempt] <;> exact forkRequestPhase e args positive

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedModelProof
