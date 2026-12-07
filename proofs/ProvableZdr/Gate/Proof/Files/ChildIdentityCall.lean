import ProvableZdr.Gate.Proof.Files.ReleaseReferences
import ProvableZdr.Gate.Proof.Files.UserCopy
import ProvableZdr.Gate.LinuxLemmas.Execve

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls

/-- Successful returns preserve the filesystem, the socket table and the existing bound
on every referenced file ID. -/
def CopyAction {α : Type} (act : SysM α) : Prop :=
  ∀ {ctx next value}, act.run ctx = .ok (value,next) → CopyFrame ctx.kernel next.kernel

namespace CopyAction

theorem ret {α} (x : α) : CopyAction (pure x) := by
  rintro _ _ _ ⟨⟩; exact .refl _

theorem stop {α} (err : Stop) : CopyAction (throw err : SysM α) := by
  rintro _ _ _ ⟨⟩

theorem seq {α β} {act : SysM α} {f : α → SysM β} (first : CopyAction act) (next : ∀ a, CopyAction (f a)) :
    CopyAction (act >>= f) := by
  intro ctx after val ran
  rw [StateT.run_bind] at ran
  cases earlier : act.run ctx with
  | error err => rw [earlier] at ran; contradiction
  | ok pair =>
    obtain ⟨x,mid⟩ := pair
    rw [earlier] at ran
    exact (first earlier).trans (next x ran)

theorem getState : CopyAction (get : SysM Context) := by rintro _ _ _ ⟨⟩; exact .refl _

theorem answer : CopyAction readAnswer := by
  rintro ⟨k,answers,events,failed,cpu⟩ _ _ ran
  cases answers <;> cases ran; exact .refl _

local macro "copy_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact getState
  | with_reducible exact answer
  | with_reducible apply ret
  | with_reducible apply stop
  | with_reducible refine seq ?_ (fun _ => ?_)
  | split)

theorem current : CopyAction getCurrent := by unfold getCurrent; repeat' copy_step
theorem task : CopyAction getCurrentTask := by unfold getCurrentTask; repeat' copy_step
theorem errors (es) : CopyAction (readErrorAnswer? es) := by unfold readErrorAnswer?; repeat' copy_step

theorem task_update (f : Task → Task) : CopyAction (modifyCurrentTask f) := by
  unfold modifyCurrentTask
  apply seq current
  intro tid
  apply seq task
  intro t ctx after value ran
  cases ran
  exact .setTask _ _ _

private theorem branch (condition : Prop) [Decidable condition] {α} (yes no : SysM α)
    (left : CopyAction yes) (right : CopyAction no) : CopyAction (if condition then yes else no) := by
  split <;> assumption

theorem setresid (kind : Setresid.Kind) (raw) : CopyAction (Setresid.execute kind raw) := by
  have reads {α : Type} {op : SysM α} (h : LinuxLemmas.Execve.Reads op) : CopyAction op := by
    intro ctx next value ran; rw [h ran]; exact .refl _
  unfold Setresid.execute
  cases kind <;> dsimp only <;> repeat' first
    | with_reducible apply branch
    | with_reducible exact task
    | with_reducible exact current
    | with_reducible exact reads LinuxLemmas.Execve.Reads.process
    | with_reducible exact reads LinuxLemmas.Execve.Reads.peekError
    | with_reducible exact reads (LinuxLemmas.Execve.Reads.require _ _)
    | with_reducible apply errors
    | with_reducible apply task_update
    | copy_step

end CopyAction

theorem returning_copy {k nr raw answers cpu result body}
    (catalogued : catalog.lookup nr = some (Handler.returning body))
    (action : CopyAction (body raw)) (ran : Syscalls.execute k nr raw answers cpu = .ok result) :
    CopyFrame k result.kernel ∧ ∃ v, result.outcome = .returns v := by
  obtain ⟨v,last,_,_,bodyRan,out,sweep,endState⟩ := dispatch_return catalogued ran
  rw [endState]
  have tables := driver_frame sweep
  exact ⟨(action bodyRan).trans ⟨tables.2.1,tables.1,fun old => driver_references old sweep⟩,v,out⟩

/-- Both child credential drops, including refusals and successful UID/GID
installation, preserve the tables used by the launch and socket proofs. -/
theorem setresid_dispatch {k nr raw answers cpu result} (number : nr = 117 ∨ nr = 119)
    (ran : Syscalls.execute k nr raw answers cpu = .ok result) :
    CopyFrame k result.kernel ∧ ∃ v, result.outcome = .returns v := by
  rcases number with rfl | rfl
  · exact returning_copy (body := Setresid.execute .user) rfl (CopyAction.setresid _ _) ran
  · exact returning_copy (body := Setresid.execute .group) rfl (CopyAction.setresid _ _) ran

end ProvableZdr.Gate.Proof.Files
