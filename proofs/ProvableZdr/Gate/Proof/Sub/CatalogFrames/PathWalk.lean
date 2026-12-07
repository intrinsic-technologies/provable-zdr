import ProvableZdr.Gate.Proof.Sub.CatalogFrames.Pipes

/-! # `ExceptT` steps in a walk

On lean-x86 `FileSystem.walk` (private) is a pure `ResolveResult` and
`Socket.Address.lookupOutcome` is gone, so the path walk needs no walk lemma. The `ExceptT`
bind, `pure`, `throw` and lift steps stay registered as `hwalk_lemma`s. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

variable {R : KernelData → KernelData → Prop} [Pre R]

/-! ## `ExceptT` over `SysM`

A computation in `ExceptT ε SysM` is a `SysM` computation of an `Except`; its bind, `pure`,
`throw` and lift are walked through their definitions. -/

section ExceptT
variable {ε : Type}

theorem from_exceptBind {k : KernelData} {α β : Type} {a : ExceptT ε SysM α}
    {f : α → ExceptT ε SysM β} (ha : From R k (α := Except ε α) a)
    (hf : ∀ x, From R k (α := Except ε β) (f x)) :
    From R k (α := Except ε β) (a >>= f : ExceptT ε SysM β) := by
  change From R k (a >>= ExceptT.bindCont f : SysM (Except ε β))
  refine From.seq ha (fun e => ?_)
  cases e with
  | error e => exact From.ret (R := R) _
  | ok x => exact hf x

theorem from_exceptPure {k : KernelData} {α : Type} (x : α) :
    From R k (α := Except ε α) (pure x : ExceptT ε SysM α) :=
  From.ret (R := R) (Except.ok x)

theorem from_exceptThrow {k : KernelData} {α : Type} (e : ε) :
    From R k (α := Except ε α) (throw e : ExceptT ε SysM α) :=
  From.ret (R := R) (Except.error e)

theorem from_exceptLift {k : KernelData} {α : Type} {x : SysM α} (h : From R k x) :
    From R k (α := Except ε α) (liftM x : ExceptT ε SysM α) :=
  From.map (R := R) Except.ok h

end ExceptT

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| first
    | with_reducible refine from_exceptBind ?_ (fun _ => ?_)
    | with_reducible exact from_exceptPure _
    | with_reducible exact from_exceptThrow _
    | with_reducible refine from_exceptLift ?_)

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
