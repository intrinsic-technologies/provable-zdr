import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.StackAccess
import ProvableZdr.Gate.Proof.Machine.Extra.ChildOpenFault

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls
open Files.WriteActions

/-- A copy handler propagates its page edits on success. A retry identifies a
growing region in the kernel from which the handler will restart. -/
structure BufferAction (base : KernelData) {α : Type} (op : SysM α) : Prop where
  ok : KernelKeeps (CopyStep base) op
  grew : ∀ {c : Context} {sid a n rem}, CopyStep base c.kernel →
    op.run c = .error (.input (.grewStack sid a n rem)) → StackAt base ⟨sid⟩ (a+n)

namespace BufferAction
variable {base : KernelData}

theorem ofQuiet {α} {op : SysM α} (ok : KernelKeeps (CopyStep base) op)
    (quiet : Files.NoGrowth op) : BufferAction base op :=
  ⟨ok, fun _ bad => (quiet _ _ _ _ _ bad).elim⟩

theorem ret {α : Type} (v : α) : BufferAction base (pure v) := ofQuiet (KernelKeeps.ret _) (Files.NoGrowth.pure _)
theorem getState : BufferAction base (get : SysM Context) := ofQuiet KernelKeeps.getState Files.NoGrowth.get
theorem answer : BufferAction base readAnswer := ofQuiet KernelKeeps.answer Files.NoGrowth.answer
theorem stop {α : Type} (err : Stop) (no : ∀ i a n r, err ≠ .input (.grewStack i a n r)) :
    BufferAction base (throw err : SysM α) :=
  ofQuiet (KernelKeeps.stop _) (fun _ _ _ _ _ eq => no _ _ _ _ (Except.error.inj eq))

theorem bind {α β} {op : SysM α} {f : α → SysM β} (first : BufferAction base op)
    (tail : ∀ x, BufferAction base (f x)) : BufferAction base (op >>= f) := by
  refine ⟨KernelKeeps.seq first.ok (fun x => (tail x).ok),?_⟩
  intro c i a n r held failed
  rcases KWalk.run_bind_error failed with left | ⟨v,mid,one,right⟩
  · exact first.grew held left
  · exact (tail v).grew (first.ok held one) right

theorem inspect {α} (f : Context → SysM α) (tail : ∀ c, CopyStep base c.kernel → BufferAction base (f c)) :
    BufferAction base (get >>= f) := by
  constructor
  · intro c last v old ran
    exact (tail c old).ok old (Transfers.run_get_bind ran)
  · intro c id a n r old fail
    exact (tail c old).grew old (by simpa only [StateT.run_bind,StateT.run_get,pure_bind] using fail)

theorem effect (e : Syscalls.Effect) (held : CopyStep base e.kernel) : BufferAction base (applyEffect e) :=
  ofQuiet (by rintro _ _ _ _ ⟨⟩; exact held) (by rintro _ _ _ _ _ ⟨⟩)

theorem update (f : KernelData → KernelData) (keep : ∀ k, CopyStep k (f k)) : BufferAction base (modifyKernel f) :=
  ofQuiet (by rintro c _ _ h ⟨⟩; exact h.trans (keep _)) (by rintro _ _ _ _ _ ⟨⟩)

theorem map {α β} (f : α → β) {op : SysM α} (h : BufferAction base op) : BufferAction base (f <$> op) := by
  constructor
  · intro c last v old ran
    rw [StateT.run_map] at ran
    cases one : op.run c with
    | error => rw [one] at ran; cases ran
    | ok pair =>
      obtain ⟨x,mid⟩ := pair
      rw [one] at ran
      cases ran
      exact h.ok old one
  · intro c i a n r old fail
    rw [StateT.run_map] at fail
    cases one : op.run c with
    | error => rw [one] at fail; cases fail; exact h.grew old one
    | ok pair => rw [one] at fail; cases pair; cases fail

theorem loop {α β} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, BufferAction base (f x a)) : BufferAction base (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact ret _
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply bind (each x z)
    rintro (_ | _) <;> first | exact ret _ | exact ih _

theorem range {β} (r : Std.Legacy.Range) (z : β) (f : Nat → β → SysM (ForInStep β))
    (each : ∀ i a, BufferAction base (f i a)) : BufferAction base (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact loop _ _ _ each

private theorem stackFault {c : Context} {t : Task} {acc addr len i a n r}
    (failed : ((privconst% LinuxUser.Syscalls.Monad LinuxUser.Syscalls.checkStackGrowthFor) t acc addr len).run c =
      .error (.input (.grewStack i a n r))) : StackAt c.kernel ⟨i⟩ (a+n) := by
  revert failed
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
  intro failed
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at failed
  repeat' (split at failed <;> try (solve | cases failed))
  rcases KWalk.run_bind_error failed with bad | ⟨b,mid,_,tail⟩
  · have quiet : Files.NoGrowth (readSucceedsOr Errno.EFAULT) := by
      unfold readSucceedsOr
      apply Files.NoGrowth.bind Files.NoGrowth.answer
      intro ans; split <;> first | apply Files.NoGrowth.pure | exact Files.NoGrowth.invalid
    exact (quiet _ _ _ _ _ bad).elim
  · cases b with
    | false => cases tail
    | true => cases tail; exact StackAt.access (by assumption)

private theorem accessForFault {c : Context} {t : Task} {acc addr len i a n r}
    (failed : (checkUserAccessFor t acc addr len).run c = .error (.input (.grewStack i a n r))) :
    StackAt c.kernel ⟨i⟩ (a+n) := by
  simp only [checkUserAccessFor,StateT.run_bind,StateT.run_get,pure_bind] at failed
  split at failed <;> first | exact stackFault failed | cases failed

theorem access (acc : AddressSpace.Access) (addr len : Nat) : BufferAction base (checkUserAccess acc addr len) := by
  refine ⟨Procs.action_read (Walk.Reads.access acc addr len),?_⟩
  intro c i a n rem prior fail
  simp only [checkUserAccess,StateT.run_bind,StateT.run_get,pure_bind] at fail
  split at fail <;> first | cases fail | exact prior.stack (accessForFault fail)

theorem stringFault {c : Context} {addr len i a n r}
    (fail : (checkUserString addr len).run c = .error (.input (.grewStack i a n r))) :
    StackAt c.kernel ⟨i⟩ (a+n) := by
  simp only [checkUserString,StateT.run_bind,StateT.run_get,pure_bind] at fail
  repeat' first | exact accessForFault fail | exact stackFault fail | (solve | cases fail) | dsimp only at fail | split at fail

end BufferAction

/-- Each retry restarts the same body. Its original error identifies the
upper mapping as a stack, so its backing kind is anonymous. -/
theorem bufferRetries {α} {op : SysM α} {ctx last : Context} {v : α} (h : KernelLayout ctx.kernel)
    (bodies : ∀ {c : Context}, KernelFrame.Grows ctx.kernel c.kernel →
      (∀ {d x}, op.run c = .ok (x,d) → CopyStep c.kernel d.kernel) ∧
      (∀ {i a n r}, op.run c = .error (.input (.grewStack i a n r)) → StackAt c.kernel ⟨i⟩ (a+n)))
    (ran : (growingStacks op).run ctx = .ok (v,last)) : KernelLayout last.kernel := by
  apply KernelFrame.stack_retries_with (S := fun k => KernelLayout k ∧ KernelFrame.Grows ctx.kernel k)
    (Q := fun _ k => KernelLayout k) ⟨h,.refl⟩ _ _ ran
  · intro c i a n r m prior failed upper
    exact ⟨prior.1.grow _ _ _ _ _ (((bodies prior.2).2 failed).anon prior.1 upper), .grow prior.2 _ _ _ _ upper⟩
  · intro c out val prior actual
    exact ((bodies prior.2).1 actual).layout prior.1

end ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
