import ProvableZdr.Gate.Proof.Sub.CatalogFrames.TtyLeaves
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.PathWalk
import ProvableZdr.Gate.Contracts.Attempt.Private

/-! # Tty walks of shared socket subroutines

Each subroutine is walked once and registered as an `hwalk_lemma`, so a handler's walk meets it
as one step instead of unfolding it at every call. Also: a loop over a range (`from_forInRange`),
the recursive iovec helpers (`copyIovecs.loop`, `checkIovecsAccess`), and the pipe wakeups
(`notifyPipeReaders`, `notifyPipeWriters`, which keep the ttys: `OpenRelease`). -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

/-! ## Walk steps -/

open Lean Meta Elab Tactic in
/-- The head constant of the operation of `From R k op` or `Walk.Act R op`. -/
def walkOpHead? (t : Expr) : MetaM (Option Name) := do
  let t := (← instantiateMVars t).consumeMData
  if t.getAppNumArgs == 0 then return none
  return t.appArg!.consumeMData.getAppFn.constName?

open Lean Meta Elab Tactic in
/-- Close a walk goal with the subroutine lemma `l : ∀ …, Walk.Act R (f …)`, after checking that
the goal's operation has the head `f`, so a walk step tries a lemma only for its own operation. -/
elab "hwalk_use " l:ident : tactic => do
  let goal ← getMainGoal
  let some gh ← walkOpHead? (← goal.getType) | throwError "hwalk_use: no operation"
  let c ← realizeGlobalConstNoOverload l
  let lh ← forallTelescope (← getConstInfo c).type fun _ b => walkOpHead? b
  unless lh == some gh do throwError "hwalk_use: another operation"
  evalTactic (← `(tactic| with_reducible exact Walk.From.of_act ($l ..)))

/-- A loop over a range keeps a preorder that each iteration keeps. -/
theorem from_forInRange {R : KernelData → KernelData → Prop} [Pre R] {k : KernelData} {β : Type}
    (r : Std.Legacy.Range) (init : β) (f : Nat → β → SysM (ForInStep β))
    (hf : ∀ x b, From R k (f x b)) : From R k (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact From.forIn _ _ _ hf

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible refine from_forInRange _ _ _ (fun _ _ => ?_))

theorem TtyKept.notifyPipeReaders (k : KernelData) (id : PipeId) (ev : BitVec 32) :
    TtyKept k (k.notifyPipeReaders id ev) := TtyKept.same (OpenRelease.notifyPipe k id ev).1.ttys
theorem TtyKept.notifyPipeWriters (k : KernelData) (id : PipeId) (ev : BitVec 32) :
    TtyKept k (k.notifyPipeWriters id ev) := TtyKept.same (OpenRelease.notifyPipe k id ev).2.ttys

/-- `ttyx_base` with the pipe wakeups. -/
macro "ttyy_base" : tactic => `(tactic| first
  | ttyx_base
  | with_reducible exact TtyKept.notifyPipeReaders _ _ _
  | with_reducible exact TtyKept.notifyPipeWriters _ _ _)

/-- `ttyx_leaf` over `ttyy_base`. -/
macro "ttyy_leaf" : tactic => `(tactic| repeat' ((try dsimp only) <;> first
  | ttyy_base
  | (intros; injections; subst_vars; done)
  | (intros; injections; subst_vars; ttyy_base)
  | ((with_reducible show Walk.ExP _ _); intro _ _; (try dsimp only); ttyy_base)
  | ((with_reducible show Walk.OptP _ _); intro _ _; (try dsimp only); ttyy_base)
  | ((with_reducible show Walk.ExP _ _); rintro ⟨_, _⟩ _; (try dsimp only); ttyy_base)
  | ((with_reducible show Walk.OptP _ _); rintro ⟨_, _⟩ _; (try dsimp only); ttyy_base)
  | owalk
  | split
  | hunfold
  | ktrans
  | eq_route))

macro_rules | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show TtyKept _ _); ttyy_leaf; done))

/-! ## Subroutines -/

set_option maxHeartbeats 2000000 in
theorem tk_heldSocket (f) : Walk.Act TtyKept (Socket.heldSocket f) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use tk_heldSocket)

set_option maxHeartbeats 2000000 in
theorem tk_readErrorAnswer (es) : Walk.Act TtyKept (readErrorAnswer? es) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use tk_readErrorAnswer)

set_option maxHeartbeats 2000000 in
theorem tk_readSucceedsOr (e) : Walk.Act TtyKept (readSucceedsOr e) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use tk_readSucceedsOr)

set_option maxHeartbeats 4000000 in
theorem tk_readUserBytes (a n) : Walk.Act TtyKept (readUserBytes a n) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use tk_readUserBytes)

set_option maxHeartbeats 4000000 in
theorem tk_writeUser32 (a v) : Walk.Act TtyKept (writeUser32 a v) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use tk_writeUser32)

set_option maxHeartbeats 4000000 in
theorem tk_writeUser64 (a v) : Walk.Act TtyKept (writeUser64 a v) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use tk_writeUser64)

set_option maxHeartbeats 4000000 in
theorem tk_readUser32 (a) : Walk.Act TtyKept (readUser32 a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use tk_readUser32)

set_option maxHeartbeats 4000000 in
theorem tk_writeUserBytes (a bs c) : Walk.Act TtyKept (writeUserBytes a bs c) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use tk_writeUserBytes)

set_option maxHeartbeats 4000000 in
theorem tk_gather (bs n) : Walk.Act TtyKept (Socket.Message.gather bs n) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use tk_gather)

set_option maxHeartbeats 2000000 in
theorem tk_copyIovecsLoop (vec : Nat) (rem : Nat) (acc : List Files.Iovec) :
    Walk.Act TtyKept (Files.copyIovecs.loop vec rem acc) := by
  induction rem generalizing acc with
  | zero => exact Walk.Act.of_from fun _ => by unfold Files.copyIovecs.loop; repeat' hwalk
  | succ rem ih =>
    exact Walk.Act.of_from fun _ => by
      unfold Files.copyIovecs.loop
      repeat' first | with_reducible exact Walk.From.of_act (ih _) | hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use tk_copyIovecsLoop)

set_option maxHeartbeats 2000000 in
theorem tk_checkIovecsAccess (acc : AddressSpace.Access) (bs : List Files.Iovec) (n : Nat) :
    Walk.Act TtyKept (Files.checkIovecsAccess acc bs n) := by
  induction bs generalizing n with
  | nil => exact Walk.Act.of_from fun _ => by unfold Files.checkIovecsAccess; repeat' hwalk
  | cons b rest ih =>
    exact Walk.Act.of_from fun _ => by
        unfold Files.checkIovecsAccess
        repeat' first
          | with_reducible exact Walk.From.of_act (ih _)
          | (injections; subst_vars; with_reducible exact Walk.From.of_act (ih _))
          | hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use tk_checkIovecsAccess)

set_option maxHeartbeats 4000000 in
theorem tk_importUserIovecs (v n) : Walk.Act TtyKept (Files.importUserIovecs v n) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use tk_importUserIovecs)

set_option maxHeartbeats 2000000 in
theorem tk_block (w) : Walk.Act TtyKept (block w) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use tk_block)

set_option maxHeartbeats 4000000 in
theorem tk_openDescription (fd) : Walk.Act TtyKept (Files.openDescription? fd) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use tk_openDescription)

set_option maxHeartbeats 4000000 in
theorem tk_tkillSend (t r s c) : Walk.Act TtyKept (Tkill.send t r s c) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use tk_tkillSend)

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
