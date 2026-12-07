import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.Dispatch

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

/-- On failure the packet has a quiet stop. On success the next operation can
still use the given kernel facts. -/
def SafeAction {α : Type} (holds : KernelData → Prop) (op : SysM α) : Prop :=
  ∀ c, holds c.kernel → match op.run c with
    | .ok (_, last) => holds last.kernel
    | .error why => Boot.QuietStop why

namespace SafeAction
variable {holds : KernelData → Prop} {α β : Type}

theorem ret (v : α) : SafeAction holds (Pure.pure v) := fun _ old => old

theorem invalid : SafeAction holds (throw (.input .invalid) : SysM α) := fun _ _ => .input _

theorem bindOp {op : SysM α} {f : α → SysM β} (first : SafeAction holds op)
    (more : ∀ v, SafeAction holds (f v)) : SafeAction holds (op >>= f) := by
  intro c old
  have ok := first c old
  rw [StateT.run_bind]
  cases got : op.run c with
  | error why => rwa [got] at ok
  | ok p =>
    obtain ⟨v, mid⟩ := p
    rw [got] at ok
    exact more v mid ok

theorem getState : SafeAction holds (get : SysM Context) := fun _ old => old

theorem answer : SafeAction holds readAnswer := by
  intro c old
  cases xs : c.answers with
  | nil =>
    have result : readAnswer.run c = .error (.input .missing) := by
      simp only [readAnswer, StateT.run_bind, StateT.run_get, pure_bind, xs]
      rfl
    rw [result]
    exact .input _
  | cons a tail =>
    have result : readAnswer.run c = .ok (a, {c with answers := tail}) := by
      simp only [readAnswer, StateT.run_bind, StateT.run_get, pure_bind, xs]
      rfl
    rw [result]
    exact old

theorem errors (allowed : List Errno) : SafeAction holds (readErrorAnswer? allowed) := by
  unfold readErrorAnswer?
  apply bindOp answer
  intro a
  cases a <;> try dsimp only
  all_goals repeat' first | apply invalid | apply ret | split

theorem reservation (table : FileTable) (limit : Nat) (ceiling : Option Nat) (minimum : Nat) :
    SafeAction holds (Syscalls.Files.DescriptorReservationChoice.read table limit ceiling minimum) := by
  unfold Syscalls.Files.DescriptorReservationChoice.read
  apply bindOp answer
  intro a
  cases a <;> try dsimp only
  all_goals repeat' first | apply invalid | apply ret | split

end SafeAction
end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
