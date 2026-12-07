import ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable.Calls
import ProvableZdr.Gate.Proof.Machine.ChildOpen
import ProvableZdr.Gate.Proof.Files.OpenExecution

/-! # `close`, `dup2`, `open` and `arch_prctl`

The calls that write the caller's descriptor table or its row. `close`, `dup2` and `arch_prctl` are
walked; `open` follows from the shape of its effect in the main proof. -/

namespace ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Files
open ProvableZdr.Gate.Proof

variable {T : FileTableId} {G : ProcessId}

/-- `KernelData.releaseOpenFile` is pure (lean-x86): `close` and `dup2` install
`releaseOpenFile` of a table update with `applyRelease`. -/
private theorem kept_releaseOpenFile_after {k m : KernelData} {x : OpenFileId} (h : Kept T G k m) :
    Kept T G k (m.releaseOpenFile x) := h.trans (Kept.of_same (Same.releaseOpenFilePure m x))

macro_rules | `(tactic| kept_base) => `(tactic| first
  | with_reducible exact Kept.of_same (Same.releaseOpenFilePure _ _)
  | (with_reducible refine kept_releaseOpenFile_after ?_))

set_option maxHeartbeats 2000000 in
theorem close_walk {origin : KernelData} (ap : Apart T G origin) (args : Files.Close.Arguments) :
    Walk.From (Kept T G) origin (Files.Close.execute args) := by
  repeat' ctwalk

/-- `DescriptorReplacement.Choice.read` reads one answer. -/
private theorem replacement_choice {origin : KernelData} (table : FileTable) (ceiling : Option Nat)
    (n : DescriptorNumber) (shared : Bool) :
    Walk.From (Kept T G) origin (Files.DescriptorReplacement.Choice.read table ceiling n shared) := by
  unfold Files.DescriptorReplacement.Choice.read
  repeat' ctwalk

private theorem replacement_limit {origin : KernelData} (r : Nat) :
    Walk.From (Kept T G) origin (resourceLimit r) := by
  unfold resourceLimit
  repeat' ctwalk

/-- `dup2`'s release (lean-x86): `applyRelease` of `DescriptorReplacement.effect` installs
the read kernel, or `install` over it, which writes the caller's table and then releases the
replaced description. -/
private theorem replacement_effect {origin kernel : KernelData} {caller : Task} {table : FileTable}
    {ceiling : Option Nat} {shared : Bool} (old : DescriptorContext kernel table)
    (replaced : Option (DescriptorContext kernel table)) (n : DescriptorNumber) (flag : Bool)
    (choice : Files.DescriptorReplacement.Choice table ceiling n shared)
    (base : Kept T G origin kernel) (away : caller.fileTable ≠ T) :
    Walk.From (Kept T G) origin
      (applyRelease (Files.DescriptorReplacement.effect kernel caller old replaced n flag choice)) := by
  have installed : Kept T G kernel
      (Files.DescriptorReplacement.install kernel caller old replaced n flag) := by
    cases replaced with
    | none => exact Kept.table_other away _
    | some r => exact kept_releaseOpenFile_after (Kept.table_other away _)
  have leaf : Kept T G origin
      (Files.DescriptorReplacement.effect kernel caller old replaced n flag choice).kernel := by
    refine base.trans ?_
    cases choice with
    | installed _ => exact installed
    | installedAfterAnswer _ => exact installed
    | growthFailed _ _ => exact Kept.refl _
    | busy _ => exact Kept.refl _
  unfold applyRelease setReleased
  with_reducible refine Walk.From.seq ?_ (fun _ => ?_)
  · with_reducible refine Walk.From.getContext _ (fun _ _ => ?_)
    try dsimp only
    with_reducible refine Walk.From.modifyCtx _ (fun _ _ => ?_)
    exact leaf
  · with_reducible apply Walk.From.ret

macro_rules | `(tactic| ctwalk_lemma) => `(tactic|
  with_reducible exact replacement_choice _ _ _ _)
macro_rules | `(tactic| ctwalk_lemma) => `(tactic|
  with_reducible refine Walk.From.seq (replacement_limit _) (fun _ => ?_))
macro_rules | `(tactic| ctwalk_lemma) => `(tactic|
  with_reducible refine replacement_effect _ _ _ _ _ (by assumption) (by assumption))

set_option maxHeartbeats 2000000 in
/-- `ksys_dup3` after its flag check. -/
private theorem replacement_walk {origin : KernelData} (ap : Apart T G origin)
    (o n : DescriptorNumber) (flag : Bool) :
    Walk.From (Kept T G) origin (Files.DescriptorReplacement.execute o n flag) := by
  unfold Files.DescriptorReplacement.execute
  repeat' ctwalk

macro_rules | `(tactic| ctwalk_lemma) => `(tactic|
  with_reducible exact replacement_walk (by assumption) _ _ _)

set_option maxHeartbeats 2000000 in
theorem dup2_walk {origin : KernelData} (ap : Apart T G origin) (args : Files.Dup2.Arguments) :
    Walk.From (Kept T G) origin (Files.Dup2.execute args) := by
  unfold Files.Dup2.execute
  repeat' ctwalk

set_option maxHeartbeats 2000000 in
theorem arch_walk {origin : KernelData} (ap : Apart T G origin) (code : BitVec 32) (addr : BitVec 64) :
    Walk.From (Kept T G) origin (ArchPrctl.execute code addr) := by
  repeat' ctwalk

/-- `open` commits a quiet change, then at most one description installed in the caller's table
(`Opens.effect_shape`). -/
theorem open_walk {origin : KernelData} (args : Files.Open.Arguments) :
    Walk.From (Kept T G) origin (Files.Open.execute args) := by
  intro ctx last v prior ran
  obtain ⟨rs, choice, ⟨mid, read⟩, eq, _⟩ := Files.open_run_effect (request := args.toRequest) ran
  obtain ⟨_, t, cur, _, tab, _⟩ := Files.open_resources_of_ok read
  rw [eq]
  refine prior.trans fun ap => ?_
  simp only [KernelData.currentTask?, Option.bind_eq_some_iff] at cur
  obtain ⟨tid, sel, row⟩ := cur
  have ne : tid ≠ pid1 := fun h => ap.away (h ▸ sel)
  obtain ⟨a, _⟩ := ap.others tid t ne row
  rcases Opens.effect_shape choice with quiet | ⟨mid, fd, target, quiet, shape⟩
  · exact Kept.of_same (.of_quiet quiet) ap
  · rw [shape]
    exact ((Kept.of_same (.of_quiet quiet)).trans (Kept.install_other (tab ▸ a) fd _ _)) ap

/-! ## The calls -/

section Calls
variable {k : KernelData} {raw : RawArguments}

/-- `open` (2). -/
theorem kept_open {answers cpu r} (ran : Syscalls.execute k 2 raw answers cpu = .ok r) :
    Kept T G k r.kernel :=
  dispatch (handler := Handler.returning fun raw => growingStacks
      (Files.Open.execute (Files.Open.Arguments.decode raw)))
    rfl (Walk.From.returning (Walk.From.growing Kept.grow (open_walk _))) ran

/-- `close` (3). -/
theorem kept_close {answers cpu r} (ap : Apart T G k)
    (ran : Syscalls.execute k 3 raw answers cpu = .ok r) : Kept T G k r.kernel :=
  dispatch (handler := Handler.returning fun raw => Files.Close.execute (Files.Close.Arguments.decode raw))
    rfl (Walk.From.returning (close_walk ap _)) ran

/-- `dup2` (33). -/
theorem kept_dup2 {answers cpu r} (ap : Apart T G k)
    (ran : Syscalls.execute k 33 raw answers cpu = .ok r) : Kept T G k r.kernel :=
  dispatch (handler := Handler.returning fun raw => Files.Dup2.execute (Files.Dup2.Arguments.decode raw))
    rfl (Walk.From.returning (dup2_walk ap _)) ran

/-- `arch_prctl` (158). -/
theorem kept_archPrctl {answers cpu r} (ap : Apart T G k)
    (ran : Syscalls.execute k 158 raw answers cpu = .ok r) : Kept T G k r.kernel :=
  dispatch (handler := Handler.returning fun raw => growingStacks
      (ArchPrctl.execute (raw.arg1.setWidth 32) raw.arg2))
    rfl (Walk.From.returning (Walk.From.growing Kept.grow (arch_walk ap _ _))) ran

end Calls

end ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable
