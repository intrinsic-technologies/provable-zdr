import ProvableZdr.Gate.Proof.Invariant.TimerTable
import ProvableZdr.Gate.Proof.Invariant.TimerChildFrames
import LinuxUserProofs.VM.Close
import ProvableZdr.Gate.Proof.Files.SocketRelease
import ProvableZdr.Gate.Contracts.Sink.Growth
import ProvableZdr.Gate.Proof.ProcFrames
import LinuxUserProofs.VM.ExitGroup

namespace ProvableZdr.Gate.Proof.Timerfd
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs

private structure Returns {α : Type} (P : α → Prop) (m : SysM α) : Prop where
  holds : ∀ {c last : Context} {v}, m.run c = .ok (v,last) → P v

private theorem ret {α} {P : α → Prop} {x} (ok : P x) : Returns P (pure x) := by
  constructor; rintro _ _ _ ⟨⟩; exact ok

private theorem stop {α} {P : α → Prop} (e : Stop) : Returns P (throw e) := by constructor; rintro _ _ _ ⟨⟩

private theorem seq {α β} {P : α → Prop} {Q : β → Prop} {m : SysM α} {f : α → SysM β}
    (pre : Returns P m) (rest : ∀ a, P a → Returns Q (f a)) : Returns Q (m >>= f) := by
  constructor
  intro c last b run
  obtain ⟨a,mid,one,two⟩ := run_bind_ok run
  exact (rest a (pre.holds one)).holds two

private theorem tail {α β} {P : β → Prop} {m : SysM α} {f : α → SysM β}
    (rest : ∀ a, Returns P (f a)) : Returns P (m >>= f) :=
  seq (P := fun _ => True) ⟨fun _ => trivial⟩ (fun a _ => rest a)

private theorem either {α} {P : α → Prop} (c : Prop) [Decidable c] {a b : SysM α}
    (left : c → Returns P a) (right : ¬c → Returns P b) : Returns P (if c then a else b) := by
  split <;> first | exact left ‹_› | exact right ‹_›

private theorem loop {α β} (P : β → Prop) (items : List α) (b : β) {f : α → β → SysM (ForInStep β)}
    (initial : P b) (each : ∀ x acc, P acc → Returns (fun s => P s.value) (f x acc)) :
    Returns P (forIn items b f) := by
  induction items generalizing b with
  | nil => exact ret initial
  | cons x xs ih =>
    rw [List.forIn_cons]
    with_reducible refine seq (Q := P) (each x b initial) ?_
    rintro (v | v) kept
    · exact ret kept
    · exact ih _ kept

local macro "exfn " nm:ident : term => pure (Lean.mkIdent
  (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Exit (`LinuxUser.Syscalls.Exit ++ nm.getId)))
local macro "unfold_exit " nm:ident : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Exit
    (`LinuxUser.Syscalls.Exit ++ nm.getId))))

end ProvableZdr.Gate.Proof.Timerfd
