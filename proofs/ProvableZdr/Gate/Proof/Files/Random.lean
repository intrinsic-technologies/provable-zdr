import ProvableZdr.Gate.Proof.Files.CopyPacket

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls

expose_eqn LinuxUser.Syscalls.Getrandom LinuxUser.Syscalls.Getrandom.readBytes as read_random_bytes_eq

/-- Reading `n` answers only moves the reply cursor. -/
private theorem answers (n : Nat) : CopyAction (readAnswers n) := by
  intro ctx last value ran
  suffices act : CopyFrom ctx.kernel (readAnswers n) from act (.refl _) ran
  unfold readAnswers
  refine CopyFrom.getContext _ (fun saved prior => ?_)
  try dsimp +zetaHave only
  split
  all_goals intro c l v _ run
  all_goals first | (cases run; done) | (cases run; exact prior)

private theorem each {α β} (xs : List α) (f : α → SysM β) (step : ∀ x, CopyAction (f x)) :
    CopyAction (xs.mapM f) := by
  induction xs with
  | nil => exact CopyAction.ret _
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact CopyAction.seq (step x) (fun _ => CopyAction.seq ih (fun _ => CopyAction.ret _))

/-- lean-x86: `readBytes` reads its answers with `readAnswers`, then checks each one
is a byte (`List.mapM`). -/
private theorem bytes (count : Nat) : CopyAction
    ((privconst% LinuxUser.Syscalls.Getrandom LinuxUser.Syscalls.Getrandom.readBytes) count) := by
  rw [read_random_bytes_eq]
  refine CopyAction.seq (answers count) (fun items => each items _ (fun a => ?_))
  cases a <;> (try dsimp +zetaHave only) <;> first
    | exact CopyAction.stop _
    | (split <;> first
        | exact CopyAction.ret _
        | exact CopyAction.stop _
        | exact CopyAction.seq (CopyAction.stop _) (fun _ => CopyAction.ret _))

/-- The first getrandom answer: a failed wait or the copy count. -/
private theorem choice (ready : Bool) (args : Getrandom.Arguments) :
    CopyAction (Getrandom.Choice.read ready args) := by
  unfold Getrandom.Choice.read
  refine CopyAction.seq CopyAction.answer (fun a => ?_)
  cases a <;> (try dsimp +zetaHave only) <;> first
    | exact CopyAction.stop _
    | (split <;> first | exact CopyAction.ret _ | exact CopyAction.stop _)

private theorem complete {k : KernelData} {args bs result}
    (ran : Getrandom.complete k args bs = some result) : CopyFrame k result.kernel := by
  let u : KernelData := if !args.has Getrandom.GRND_INSECURE then {k with randomReady := true} else k
  have first : CopyFrame k u := by
    unfold u
    split <;> exact ⟨rfl,rfl,fun old => ⟨old.tree,old.cwd,old.opened,old.spaces,old.execs⟩⟩
  unfold Getrandom.complete at ran
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at ran
  obtain ⟨_,_,rest⟩ := ran
  split at rest <;> simp only [Option.bind_eq_some_iff,Option.some.injEq] at rest
  · obtain ⟨_,_,rfl⟩ := rest
    exact first
  · obtain ⟨next,copied,rfl⟩ := rest
    exact first.trans (copy_frame copied)

private theorem body (args : Getrandom.Arguments) : CopyAction (Getrandom.execute args) := by
  intro ctx last val ran
  suffices act : CopyFrom ctx.kernel (Getrandom.execute args) from act (.refl _) ran
  unfold Getrandom.execute
  repeat' first
    | (with_reducible apply CopyFrom.effect; exact CopyFrame.trans (by assumption) (complete (by assumption)))
    | ((try dsimp only) <;> first
        | with_reducible apply CopyFrom.of_action (CopyAction.ret _)
        | with_reducible apply CopyFrom.of_action (CopyAction.stop _)
        | with_reducible apply CopyFrom.of_action (bytes _)
        | with_reducible apply CopyFrom.of_action (choice _ _)
        | with_reducible exact CopyFrom.of_action CopyAction.answer
        | with_reducible exact CopyFrom.of_action CopyAction.space
        | with_reducible apply CopyFrom.of_action (CopyAction.shortFault ..)
        | with_reducible apply CopyFrom.of_action (CopyAction.access ..)
        | with_reducible refine CopyFrom.getContext _ (fun _ saved => ?_)
        | with_reducible apply CopyFrom.branch
        | with_reducible refine CopyFrom.seq ?_ (fun _ => ?_)
        | split)

/-- Actual random bytes may be copied across pages and short counts are
allowed. Every returning dispatch keeps the filesystem and the sockets. -/
theorem getrandom_dispatch {k raw answers cpu result}
    (ran : Syscalls.execute k 318 raw answers cpu = .ok result) :
    CopyFrame k result.kernel ∧ ∃ v, result.outcome = .returns v :=
  returning_copy (body := fun raw => growingStacks (Getrandom.execute (Getrandom.Arguments.decode raw)))
    rfl (CopyAction.growing (body _)) ran

/-- Recording a thread's clear-child-TID address defers the store to exit. -/
theorem set_tid_address_dispatch {k raw answers cpu result}
    (ran : Syscalls.execute k 218 raw answers cpu = .ok result) :
    CopyFrame k result.kernel ∧ ∃ v, result.outcome = .returns v := by
  apply returning_copy (body := fun raw => SetTidAddress.execute raw.arg1) rfl _ ran
  unfold SetTidAddress.execute
  exact CopyAction.seq CopyAction.current (fun _ =>
    CopyAction.seq (CopyAction.task_update _) (fun _ => CopyAction.ret _))

end ProvableZdr.Gate.Proof.Files
