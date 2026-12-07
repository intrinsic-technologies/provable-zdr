import ProvableZdr.Gate.Proof.Sub.CatalogFrames.KeptSlow
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.SealWalk

/-! # Row 302 (`prlimit64`) keeps every table

Footprint `.kept`. The walk runs under `KP`, `Kept .kept` behind a structure: every subroutine rule
stated for `Kept _` (the copy-out rules of `Kept` among them, which do not check the head of the
step before unifying and so cost a long unification on each step of this walk) fails at once on the
relation. The steps it needs come back as head-guarded rules (`walk_head`): the copy-out of the old
pair and the reply choice are walked once, as subroutines (`kept_storePair`, `kept_choiceRead`). -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

/-- `Kept .kept`, opaque to the walk's rules for `Kept _`. -/
structure KP (k u : KernelData) : Prop where
  kept : Kept .kept k u

instance : Pre KP := ⟨fun k => ⟨Kept.refl .kept k⟩, fun a b => ⟨a.kept.trans b.kept⟩⟩

theorem KP.act {α : Type} {op : SysM α} (h : Walk.Act (Kept .kept) op) : Walk.Act KP op :=
  fun ran => ⟨h ran⟩

theorem KP.from {k : KernelData} {α : Type} {op : SysM α} (h : From (Kept .kept) k op) :
    From KP k op :=
  fun prior ran => ⟨h prior.kept ran⟩

macro_rules
  | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show KP _ _); refine ⟨?_⟩; hwalk_leaf))

set_option maxHeartbeats 2000000 in
theorem kept_storePair {k kernel : KernelData} (h : Kept .kept k kernel) (address pair count) :
    From (Kept .kept) k (Prlimit64.storePair kernel address pair count) := by
  repeat' hwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "storePair"; (with_reducible refine KP.from (kept_storePair ?_ _ _ _)); (refine KP.kept ?_); hwalk_trans))

set_option maxHeartbeats 1000000 in
theorem kept_choiceRead (arguments target newRead) : Walk.Act (Kept .kept)
    (Prlimit64.Choice.read arguments target newRead) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "Choice.read"; with_reducible exact Walk.From.of_act (KP.act (kept_choiceRead _ _ _))))

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "writeUserScalar"; with_reducible exact Walk.From.of_act (KP.act (kept_writeUserScalar _ _ _ _))))
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "writeUserBytesWithCount"; with_reducible exact Walk.From.of_act (KP.act (kept_writeUserBytesWithCount _ _ _ _ _))))

set_option maxHeartbeats 20000000 in
theorem kp_prlimit64 a : Walk.Act KP (Prlimit64.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

theorem kept_prlimit64 a : Walk.Act (Kept .kept) (Prlimit64.execute a) :=
  fun ran => (kp_prlimit64 a ran).kept

theorem frame_302 : HandlerFrame 302 (Handler.returning fun raw =>
    growingStacks (Prlimit64.execute (Prlimit64.Arguments.decode raw))) :=
  handlerFrame_of_kept fun _ => act_returning (kept_growing (kept_prlimit64 _))

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
