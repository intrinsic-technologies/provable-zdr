import ProvableZdr.Gate.Proof.Sub.CatalogFrames.TtyLeaves

/-! # Exit stages in the tty walk

The main proof's `Quiet.TtyExit` proves that the exit machinery keeps the tty table (`TtyExit.Keeps`):
the stages (`TtyExit.stages`), one stage (`TtyExit.advance`), a group commit, and the exec
completion. `from_ttyKeeps` turns such a fact into a step of the tty walk; they are registered
as `hwalk_lemma`, so the walk never unfolds the exit stages. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

theorem from_ttyKeeps {k : KernelData} {α : Type} {op : SysM α}
    (h : ∀ base, TtyExit.Keeps base op) : From TtyKept k op := by
  intro ctx last v prior ran
  have same : last.kernel.ttys = ctx.kernel.ttys := h ctx.kernel rfl ran
  exact prior.trans (TtyKept.of_ttys same)

macro_rules
  | `(tactic| hwalk_lemma) =>
    `(tactic| with_reducible exact from_ttyKeeps (fun b => TtyExit.stages b _ _ _))
macro_rules
  | `(tactic| hwalk_lemma) =>
    `(tactic| with_reducible exact from_ttyKeeps (fun b => TtyExit.advance b _ _))
macro_rules
  | `(tactic| hwalk_lemma) =>
    `(tactic| with_reducible exact from_ttyKeeps (fun b => TtyExit.advanceExit b _))
macro_rules
  | `(tactic| hwalk_lemma) =>
    `(tactic| with_reducible exact from_ttyKeeps (fun b => TtyExit.execComplete b _))
macro_rules
  | `(tactic| hwalk_lemma) =>
    `(tactic| with_reducible exact from_ttyKeeps (fun b => TtyExit.finishExec b))
macro_rules
  | `(tactic| hwalk_lemma) =>
    `(tactic| with_reducible exact from_ttyKeeps (fun b =>
      (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.TtyExit ProvableZdr.Gate.Proof.Quiet.TtyExit.commitGroup)
        b _ _))

/-- A thread's exit start keeps the ttys. -/
theorem TtyKept.beginThread (k : KernelData) (tid task status pf) :
    TtyKept k (Syscalls.Exit.beginThread k tid task status pf) :=
  TtyKept.of_ttys (beginThread_ttys k tid task status pf)

theorem TtyKept.beginThreadNoCurrent (k : KernelData) (tid task status pf) :
    TtyKept k { Syscalls.Exit.beginThread k tid task status pf with current := none } :=
  TtyKept.of_ttys (beginThread_ttys k tid task status pf)

macro_rules
  | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show TtyKept _ _); first
    | exact TtyKept.beginThread _ _ _ _ _
    | exact TtyKept.beginThreadNoCurrent _ _ _ _ _))

set_option maxHeartbeats 4000000 in
theorem tk_exitGroup a : Walk.Act TtyKept (ExitGroup.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

theorem frame_231 : HandlerFrame 231
    (fun raw => growingStacks (ExitGroup.execute (raw.arg1.setWidth 32))) :=
  handlerFrame_of_tty rfl fun _ => tty_growing (tk_exitGroup _)

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
