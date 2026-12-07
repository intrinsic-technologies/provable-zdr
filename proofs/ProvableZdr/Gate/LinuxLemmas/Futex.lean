import LinuxUser.Syscalls.Futex
import ProvableZdr.Gate.Contracts.Attempt.Private

/-! # Futex choice lemmas (lean-x86)

In lean-x86, `Futex.wake` and futex requeue read their selected waiters through
`Futex.WaiterChoice.read` (the private `WaiterChoice.readFrom` loop), and `Futex.wakeAt` reads
`Futex.KernelWakeChoice.read`. Both operations consume answers without modifying kernel state or
events. `AnswersOnly op` captures this property; `AnswersOnly.kernel`, `AnswersOnly.events`, and
`AnswersOnly.context` discharge these steps in handler walks. -/
namespace ProvableZdr.Gate.LinuxLemmas.Futex
open LinuxUser LinuxUser.Syscalls

/-- A successful run changes the answers only. -/
def AnswersOnly {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx v last}, op.run ctx = .ok (v, last) → last = { ctx with answers := last.answers }

namespace AnswersOnly

theorem pure {α : Type} (x : α) : AnswersOnly (Pure.pure x : SysM α) := by
  intro ctx v last ran
  cases ran
  rfl

theorem stop {α : Type} (s : Stop) : AnswersOnly (throw s : SysM α) := by
  intro ctx v last ran
  cases ran

theorem answer : AnswersOnly readAnswer := by
  rintro ⟨k, ans, log, failed, cpu⟩ v last ran
  cases ans <;> cases ran <;> rfl

theorem bind {α β : Type} {x : SysM α} {f : α → SysM β} (hx : AnswersOnly x)
    (hf : ∀ a, AnswersOnly (f a)) : AnswersOnly (x >>= f) := by
  intro ctx v last ran
  rw [StateT.run_bind] at ran
  cases hr : x.run ctx with
  | error e => rw [hr] at ran; cases ran
  | ok p =>
    obtain ⟨a, mid⟩ := p
    rw [hr] at ran
    have step : (f a).run mid = .ok (v, last) := ran
    have first := hx hr
    have second := hf a step
    obtain ⟨k, ans, log, failed, cpu⟩ := ctx
    obtain ⟨k1, ans1, log1, failed1, cpu1⟩ := mid
    obtain ⟨k2, ans2, log2, failed2, cpu2⟩ := last
    cases first
    cases second
    rfl

end AnswersOnly

/-- `Futex.WaiterChoice.readFrom` (private) reads answers only. -/
private theorem readFrom (eligible : List Tid) (count : Nat) :
    ∀ remaining selected distinct waiting full,
      AnswersOnly ((privconst% LinuxUser.Syscalls.Futex LinuxUser.Syscalls.Futex.WaiterChoice.readFrom)
        eligible count remaining selected distinct waiting full) := by
  intro remaining
  induction remaining with
  | zero =>
    intro selected distinct waiting full
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Futex `LinuxUser.Syscalls.Futex.WaiterChoice.readFrom))))
    try dsimp only
    exact AnswersOnly.pure _
  | succ remaining ih =>
    intro selected distinct waiting full
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Futex `LinuxUser.Syscalls.Futex.WaiterChoice.readFrom))))
    try dsimp only
    refine AnswersOnly.bind AnswersOnly.answer (fun a => ?_)
    repeat' first
      | exact ih _ _ _ _
      | exact AnswersOnly.stop _
      | (try dsimp only) <;> split

/-- The waiters a wake or requeue selects are read from the answers only. -/
theorem waiterChoice (eligible : List Tid) (count : Nat) :
    AnswersOnly (Futex.WaiterChoice.read eligible count) := by
  unfold Futex.WaiterChoice.read
  exact readFrom eligible count _ _ _ _ _

/-- The kernel wake's key-lookup choice is read from the answers only. -/
theorem kernelWakeChoice : AnswersOnly Futex.KernelWakeChoice.read := by
  unfold Futex.KernelWakeChoice.read
  refine AnswersOnly.bind AnswersOnly.answer (fun a => ?_)
  repeat' first
    | exact AnswersOnly.pure _
    | exact AnswersOnly.stop _
    | (try dsimp only) <;> split

/-! Run forms. Use these rather than dot notation on `waiterChoice _ _`: `AnswersOnly` unfolds to a
`∀` with implicit binders, so `(waiterChoice _ _).kernel` instantiates them before the field. -/

theorem waiterChoice_kernel {eligible : List Tid} {count : Nat} {ctx last : Context}
    {v : Futex.WaiterChoice eligible count}
    (ran : (Futex.WaiterChoice.read eligible count).run ctx = .ok (v, last)) : last.kernel = ctx.kernel := by
  have same := congrArg Context.kernel (waiterChoice eligible count ran)
  exact same

theorem waiterChoice_events {eligible : List Tid} {count : Nat} {ctx last : Context}
    {v : Futex.WaiterChoice eligible count}
    (ran : (Futex.WaiterChoice.read eligible count).run ctx = .ok (v, last)) : last.events = ctx.events := by
  have same := congrArg Context.events (waiterChoice eligible count ran)
  exact same

theorem kernelWakeChoice_kernel {ctx last : Context} {v : Futex.KernelWakeChoice}
    (ran : Futex.KernelWakeChoice.read.run ctx = .ok (v, last)) : last.kernel = ctx.kernel := by
  have same := congrArg Context.kernel (kernelWakeChoice ran)
  exact same

theorem kernelWakeChoice_events {ctx last : Context} {v : Futex.KernelWakeChoice}
    (ran : Futex.KernelWakeChoice.read.run ctx = .ok (v, last)) : last.events = ctx.events := by
  have same := congrArg Context.events (kernelWakeChoice ran)
  exact same

private theorem bind_ok {α β : Type} {x : SysM α} {f : α → SysM β} {ctx last : Context} {v : β}
    (ran : (x >>= f).run ctx = .ok (v, last)) :
    ∃ a mid, x.run ctx = .ok (a, mid) ∧ (f a).run mid = .ok (v, last) := by
  rw [StateT.run_bind] at ran
  cases hr : x.run ctx with
  | error e => rw [hr] at ran; cases ran
  | ok p =>
    obtain ⟨a, mid⟩ := p
    rw [hr] at ran
    exact ⟨a, mid, rfl, ran⟩

/-- A wake with no eligible waiter selects none (`WaiterChoice.waiting`) and leaves the kernel. -/
theorem wake_kernel_of_waiters_nil {key : FutexKey} {count : Nat} {bits : BitVec 32}
    {ctx last : Context} {v : Nat} (empty : Futex.waiters ctx.kernel key bits = [])
    (ran : (Futex.wake key count bits).run ctx = .ok (v, last)) : last.kernel = ctx.kernel := by
  unfold Futex.wake at ran
  obtain ⟨c0, ctx0, got, ran⟩ := bind_ok ran
  cases got
  obtain ⟨choice, mid, read, ran⟩ := bind_ok ran
  have same := waiterChoice_kernel read
  obtain ⟨selected, distinct, waiting, full⟩ := choice
  have nil : selected = [] := by
    cases selected with
    | nil => rfl
    | cons tid rest =>
      have h := waiting tid (List.mem_cons_self ..)
      rw [empty] at h
      cases h
  subst nil
  obtain ⟨u, mid2, set, fin⟩ := bind_ok ran
  cases set
  cases fin
  exact same

end ProvableZdr.Gate.LinuxLemmas.Futex
