import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.SealSock2

/-! # `SealKept` for `write` and `writev`

The targets of a write, the dispatch on the open-file kind (`FileOperations.write`/`writev`)
and the two calls. A target that reads the descriptor of the kernel `kernel` it was looked up
in takes `SealKept k kernel`, the walk's hypothesis at the lookup. -/

set_option linter.ambiguousOpen false

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

/-- A driver's write method: only the null device has one, and it only computes. -/
theorem sk_driverWrite (d : DriverFile) (m : TransferRequest → SysM (BitVec 64))
    (h : d.write? = some m) (req : TransferRequest) : Walk.Act SealKept (m req) := by
  cases d <;> simp only [DriverFile.write?, reduceCtorEq, Option.some.injEq] at h
  subst h
  exact Walk.Act.of_from (R := SealKept) fun _ => Walk.From.ret _

open Lean Elab Tactic Meta in
/-- Fails unless the walk goal's operation is an application of a local variable. -/
elab "walk_head_fvar" : tactic => do
  let ty := (← instantiateMVars (← getMainTarget)).consumeMData
  unless ty.getAppFn.isConstOf ``Walk.From do throwError "walk_head_fvar: not a walk goal"
  unless ty.appArg!.consumeMData.getAppFn.isFVar do throwError "walk_head_fvar: no local head"

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head_fvar; exact Walk.From.of_act (sk_driverWrite _ _ ‹_› _)))

theorem sk_requireHolds (r : Recorded Bool) (f : MissingFact) : Walk.Act SealKept (r.requireHolds f) :=
  Walk.Act.of_from fun _ => by unfold Recorded.requireHolds; repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "requireHolds"; with_reducible exact Walk.From.of_act (sk_requireHolds _ _)))

theorem sk_writevChoiceRead {table : FileTable} (kernel : KernelData)
    (c : Files.Writev.FileTarget.Context kernel table) (r) :
    Walk.Act SealKept (Files.Writev.FileTarget.Choice.read kernel c r) :=
  Walk.Act.of_from fun _ => by unfold Files.Writev.FileTarget.Choice.read; repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "Writev.FileTarget.Choice.read"; with_reducible exact Walk.From.of_act (sk_writevChoiceRead _ _ _)))

/-- The reply of a `writev` on a file or a tty. Its type `Choice kernel context` is not reducibly
the file or tty choice, so the walk's reducible steps do not apply to it. -/
theorem sk_writevChoiceReadAll {table : FileTable} (kernel : KernelData)
    (c : Files.Writev.Context kernel table) : Walk.Act SealKept (Files.Writev.Choice.read kernel c) := by
  cases c with
  | file ctx => exact sk_writevChoiceRead kernel ctx _
  | tty ctx =>
    show Walk.Act SealKept (Files.TtyWriteChoice.read (ctx.openFile.hasFlag Files.OpenFlags.O_NONBLOCK)
        ctx.iovecs.request ctx.bound)
    exact Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "Writev.Choice.read"; exact Walk.From.of_act (sk_writevChoiceReadAll _ _)))

theorem sk_eventfdWrite (a b c d e) : Walk.Act SealKept (Eventfd.write a b c d e) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "Eventfd.write"; with_reducible exact Walk.From.of_act (sk_eventfdWrite _ _ _ _ _)))

theorem sk_pipeWrite (a b c d e) : Walk.Act SealKept (Pipe.write a b c d e) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "Pipe.write"; with_reducible exact Walk.From.of_act (sk_pipeWrite _ _ _ _ _)))

theorem sk_pipeVector (a b c d e) : Walk.Act SealKept (Pipe.vector a b c d e true) := by
  refine Walk.Act.of_from fun _ => ?_
  unfold Pipe.vector
  simp only [↓reduceIte]
  repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "Pipe.vector"; with_reducible exact Walk.From.of_act (sk_pipeVector _ _ _ _ _)))

theorem sk_writeFile {kernel : KernelData} {table : FileTable} (d : Files.DescriptorContext kernel table)
    (space b c) (k : KernelData) (hk : SealKept k kernel) :
    Walk.From SealKept k (Files.Write.executeFile d space b c) := by
  repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "Write.executeFile"; exact sk_writeFile _ _ _ _ _ (by assumption)))

theorem sk_writeTty {kernel : KernelData} {table : FileTable} (d : Files.DescriptorContext kernel table)
    (id target access space b c) (k : KernelData) (hk : SealKept k kernel) :
    Walk.From SealKept k (Files.Write.executeTty d id target access space b c) := by
  repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "Write.executeTty"; exact sk_writeTty _ _ _ _ _ _ _ _ (by assumption)))

theorem sk_writevFile {kernel : KernelData} {table : FileTable} (d : Files.DescriptorContext kernel table)
    (space v c) (k : KernelData) (hk : SealKept k kernel) :
    Walk.From SealKept k (Files.Writev.executeFile d space v c) := by
  repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "Writev.executeFile"; exact sk_writevFile _ _ _ _ _ (by assumption)))

theorem sk_writevTty {kernel : KernelData} {table : FileTable} (d : Files.DescriptorContext kernel table)
    (id target access space v c) (k : KernelData) (hk : SealKept k kernel) :
    Walk.From SealKept k (Files.Writev.executeTty d id target access space v c) := by
  repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "Writev.executeTty"; exact sk_writevTty _ _ _ _ _ _ _ _ (by assumption)))

theorem sk_fileOpsWrite {kernel : KernelData} {table : FileTable} (d : Files.DescriptorContext kernel table)
    (space b c access) (k : KernelData) (hk : SealKept k kernel) :
    Walk.From SealKept k (Files.FileOperations.write d space b c access) := by
  repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "FileOperations.write"; exact sk_fileOpsWrite _ _ _ _ _ _ (by assumption)))

theorem sk_fileOpsWritev {kernel : KernelData} {table : FileTable} (d : Files.DescriptorContext kernel table)
    (space v c access) (k : KernelData) (hk : SealKept k kernel) :
    Walk.From SealKept k (Files.FileOperations.writev d space v c access) := by
  repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "FileOperations.writev"; exact sk_fileOpsWritev _ _ _ _ _ _ (by assumption)))

theorem sk_writeExecute (a) : Walk.Act SealKept (Files.Write.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

theorem sk_writevExecute (a) : Walk.Act SealKept (Files.Writev.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

end ProvableZdr.Gate.Proof.Quiet.Handlers
