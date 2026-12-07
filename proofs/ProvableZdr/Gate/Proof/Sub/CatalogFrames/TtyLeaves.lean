import ProvableZdr.Gate.Proof.Sub.CatalogFrames.Pipes
import ProvableZdr.Gate.Proof.Machine.Quiet.TtyExit
import ProvableZdr.Gate.LinuxLemmas.UserMemory

/-! # More leaves for the tty walk, and rows with the empty footprint

The tty walk (`TtyWalk`), extended with:

- `setSignalMask`, which changes only tasks (`setSignalMask_fields`);
- a stack growth (`TtyKept.grow`);
- the `Option`/`Except` result alternatives (`intro` the produced kernel and its equation);
- `Exit.fatal`, a group death at a signal (`TtyExit.fatal`);
- `writeUserScalar` and `writeUserBytesWithCount`, walked once and registered as `hwalk_lemma`.

A row whose footprint is `{}` needs only the tty half of `HandlerEffect`
(`handlerFrame_of_tty`): `HandlerTables {}` is vacuous. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

theorem TtyKept.setSignalMask (k : KernelData) (tid mask) : TtyKept k (k.setSignalMask tid mask) :=
  TtyKept.of_ttys (congrArg Prod.fst (setSignalMask_fields k tid mask))

theorem TtyKept.grow (k : KernelData) (id : AddressSpaceId) (start count : Nat)
    (perm : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    TtyKept k (StackGrowth.grow k id start count perm kind) := by
  refine TtyKept.of_ttys ?_
  unfold StackGrowth.grow
  split <;> rfl

/-- A group death keeps every tty (`TtyExit.fatal`). -/
theorem from_ttyFatal {k : KernelData} (pid : ProcessId) (status : ExitStatus) :
    From TtyKept k (Exit.fatal pid status) := by
  intro ctx last v prior ran
  have same : last.kernel.ttys = ctx.kernel.ttys := TtyExit.fatal ctx.kernel pid status rfl ran
  exact prior.trans (TtyKept.of_ttys same)

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact from_ttyFatal _ _)

/-! ## The tty walk, extended -/

/-- The tty closers, with `setSignalMask` and stack growth. -/
macro "ttyx_base" : tactic => `(tactic| first
  | tty_base
  | with_reducible exact TtyKept.setSignalMask _ _ _
  | with_reducible exact TtyKept.grow _ _ _ _ _ _)

/-- Close `TtyKept k u` by unfolding the update; results of `Option` and `Except` computations
are introduced with their equations. -/
macro "ttyx_leaf" : tactic => `(tactic| repeat' ((try dsimp only) <;> first
  | ttyx_base
  | (intros; injections; subst_vars; done)
  | (intros; injections; subst_vars; ttyx_base)
  | ((with_reducible show Walk.ExP _ _); intro _ _; (try dsimp only); ttyx_base)
  | ((with_reducible show Walk.OptP _ _); intro _ _; (try dsimp only); ttyx_base)
  | ((with_reducible show Walk.ExP _ _); rintro ⟨_, _⟩ _; (try dsimp only); ttyx_base)
  | ((with_reducible show Walk.OptP _ _); rintro ⟨_, _⟩ _; (try dsimp only); ttyx_base)
  | owalk
  | split
  | hunfold
  | ktrans
  | eq_route))

macro_rules | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show TtyKept _ _); ttyx_leaf; done))

/-! ## Shared subroutines -/

set_option maxHeartbeats 1000000 in
theorem tk_writeUserScalar (n a v) : Walk.Act TtyKept ((privconst% LinuxUser.Syscalls.UserMemory LinuxUser.Syscalls.writeUserScalar) n a v) :=
  Walk.Act.of_from fun _ => by rw [ProvableZdr.Gate.LinuxLemmas.writeUserScalar_def]; repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (tk_writeUserScalar _ _ _))

set_option maxHeartbeats 1000000 in
theorem tk_writeUserBytesWithCount (a bs n full) :
    Walk.Act TtyKept (writeUserBytesWithCount a bs n full) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) =>
    `(tactic| with_reducible exact Walk.From.of_act (tk_writeUserBytesWithCount _ _ _ _))

/-! ## From walks to `HandlerFrame` -/

theorem tty_growing {α : Type} {body : SysM α} (h : Walk.Act TtyKept body) :
    Walk.Act TtyKept (growingStacks body) := act_growing TtyKept.grow h

/-- A row with the empty footprint needs only the tty frame. -/
theorem handlerFrame_of_tty {nr : Nat} {handler : Handler} (row : footprint nr = {})
    (walk : ∀ raw, Walk.Act TtyKept (handler raw)) : HandlerFrame nr handler := by
  intro raw _ _ _ ran
  refine ⟨fun _ => walk raw ran, fun _ _ _ => ?_⟩
  rw [row]
  exact ⟨fun f => absurd f (by decide), fun p => absurd p (by decide),
    fun o => absurd o (by decide), fun ne => absurd rfl ne⟩

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
