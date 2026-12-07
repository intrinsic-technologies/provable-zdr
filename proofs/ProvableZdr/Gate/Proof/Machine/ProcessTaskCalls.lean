import ProvableZdr.Gate.Proof.Machine.ProcessHandlers

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls
open Files.WriteActions.KernelKeeps

local macro "task_setter_step" credentials:term : tactic => `(tactic| (try dsimp only) <;> first
    | with_reducible apply $credentials
    | with_reducible exact action_read (Walk.Reads.errors _)
    | with_reducible exact task
    | with_reducible exact process
    | with_reducible exact current
    | with_reducible exact peekError
    | with_reducible exact required _ _
    | with_reducible exact getState
    | with_reducible apply ret
    | with_reducible apply stop
    | with_reducible apply branch
    | with_reducible refine seq ?_ (fun _ => ?_)
    | split)

set_option maxHeartbeats 800000 in
theorem setresid_preserves {S : KernelData → Prop} (kind : Setresid.Kind) (raw : RawArguments)
    (credentials : ∀ f : Task → Credentials, Files.WriteActions.KernelKeeps S
      (modifyCurrentTask fun t => {t with credentials := f t})) :
    Files.WriteActions.KernelKeeps S (Setresid.execute kind raw) := by
  unfold Setresid.execute
  cases kind <;> dsimp only <;> apply Files.WriteActions.KernelKeeps.branch
  all_goals repeat' task_setter_step credentials

theorem tid_address_preserves {S : KernelData → Prop} (ptr : BitVec 64)
    (save : Files.WriteActions.KernelKeeps S (modifyCurrentTask fun t => {t with clearChildTid := ptr})) :
    Files.WriteActions.KernelKeeps S (SetTidAddress.execute ptr) := by
  unfold SetTidAddress.execute
  exact seq current (fun _ => seq save (fun _ => ret _))

/-- The ID setters modify only credentials or the clear-child-TID address.
The returning caller retains its process and resource rows through delivery. -/
theorem task_setter_completed {s u : KernelState} {tid nr raw answers r es child}
    (mi : MachineInv s) (old : Facts s.external child) (number : nr = 117 ∨ nr = 119 ∨ nr = 218)
    (ran : Syscalls.execute s.external nr raw answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child := by
  have h := HandlerState.of_machine mi old
  have creds (f : Task → Credentials) : StateAction child
      (modifyCurrentTask fun t => {t with credentials := f t}) :=
    StateAction.modifyTask (fun t => {t with credentials := f t}) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  apply HandlerResult.complete _ done_
  rcases number with rfl | rfl | rfl
  · exact Handles.dispatch (handler := Handler.returning (Setresid.execute .user)) h rfl
      (Handles.returning (setresid_preserves .user _ creds)) ran
  · exact Handles.dispatch (handler := Handler.returning (Setresid.execute .group)) h rfl
      (Handles.returning (setresid_preserves .group _ creds)) ran
  · exact Handles.dispatch (handler := Handler.returning fun x => SetTidAddress.execute x.arg1) h rfl
      (Handles.returning (tid_address_preserves raw.arg1 (StateAction.modifyTask (fun t => {t with clearChildTid := raw.arg1}) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)))) ran

end ProvableZdr.Gate.Proof.Procs
