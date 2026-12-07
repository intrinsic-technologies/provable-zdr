import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeRows

/-! # `PipeKept` for `read` and `readv`

Each target of a read only consumes: a pipe read takes from the front of its pipe, a socket
receive dequeues, and the other targets do not touch the pipes. A target that reads the
descriptor of the kernel `kernel` it was looked up in takes `PipeKept k kernel`. -/

set_option linter.ambiguousOpen false

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

/-- A driver's read method: only the null device has one, and it only computes. -/
theorem pk_driverRead (d : DriverFile) (m : TransferRequest → SysM (BitVec 64))
    (h : d.read? = some m) (req : TransferRequest) : Walk.Act PipeKept (m req) := by
  cases d <;> simp only [DriverFile.read?, reduceCtorEq, Option.some.injEq] at h
  subst h
  exact Walk.Act.of_from (R := PipeKept) fun _ => Walk.From.ret _

open Lean Elab Tactic Meta in
/-- Fails unless the walk goal's operation is an application of a local variable. -/
elab "pipe_head_fvar" : tactic => do
  let ty := (← instantiateMVars (← getMainTarget)).consumeMData
  unless ty.getAppFn.isConstOf ``Walk.From do throwError "pipe_head_fvar: not a walk goal"
  unless ty.appArg!.consumeMData.getAppFn.isFVar do throwError "pipe_head_fvar: no local head"

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head_fvar; exact Walk.From.of_act (pk_driverRead _ _ ‹_› _)))

theorem pk_eventfdRead (a b c d e) : Walk.Act PipeKept (Eventfd.read a b c d e) :=
  Walk.Act.of_from fun _ => by unfold Eventfd.read; repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Eventfd.read"; exact Walk.From.of_act (pk_eventfdRead _ _ _ _ _)))

theorem pk_timerfdRead (a b c d e) : Walk.Act PipeKept (Timerfd.read a b c d e) :=
  Walk.Act.of_from fun _ => by unfold Timerfd.read; repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Timerfd.read"; exact Walk.From.of_act (pk_timerfdRead _ _ _ _ _)))

theorem pk_pipeRead (a b c d e) : Walk.Act PipeKept (Pipe.read a b c d e) :=
  Walk.Act.of_from fun _ => by unfold Pipe.read; repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Pipe.read"; exact Walk.From.of_act (pk_pipeRead _ _ _ _ _)))

theorem pk_pipeVectorRead (a b c d e) : Walk.Act PipeKept (Pipe.vector a b c d e false) := by
  refine Walk.Act.of_from fun _ => ?_
  unfold Pipe.vector
  simp only [Bool.false_eq_true, ↓reduceIte]
  repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Pipe.vector"; exact Walk.From.of_act (pk_pipeVectorRead _ _ _ _ _)))

/-! ## Socket receive -/

theorem pk_vsockReceive (i r) : Walk.Act PipeKept (Socket.Vsock.receive i r) :=
  Walk.Act.of_from fun _ => by unfold Socket.Vsock.receive; repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Vsock.receive"; exact Walk.From.of_act (pk_vsockReceive _ _)))

theorem pk_receive (t a) : Walk.Act PipeKept (Socket.Transfer.receive t a) :=
  Walk.Act.of_from fun _ => by unfold Socket.Transfer.receive; repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Transfer.receive"; exact Walk.From.of_act (pk_receive _ _)))

theorem pk_socketVectorRead (f fl a c) : Walk.Act PipeKept (Socket.Transfer.vector f fl a c false) := by
  refine Walk.Act.of_from fun _ => ?_
  unfold Socket.Transfer.vector
  simp only [Bool.false_eq_true, ↓reduceIte]
  repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Transfer.vector"; exact Walk.From.of_act (pk_socketVectorRead _ _ _ _)))

/-! ## Files and ttys -/

/-- The tty read's effect: its choice type `Choice kernel (.tty c)` is not reducibly `Unit`. -/
theorem pk_readTtyEffect {table : FileTable} (kernel : KernelData)
    (c : Files.Read.TtyTarget.Context kernel table) (k : KernelData) (hk : PipeKept k kernel) :
    Walk.From PipeKept k (Files.Read.effect kernel (.tty c) ()) := by
  show Walk.From PipeKept k ((privconst% LinuxUser.Syscalls.Files.Read.Targets
    LinuxUser.Syscalls.Files.Read.TtyTarget.effect) kernel c ())
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.TtyTarget.effect))))
  repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Read.effect"; exact pk_readTtyEffect _ _ _ (by assumption)))

theorem pk_readFile {kernel : KernelData} {table : FileTable} (d : Files.DescriptorContext kernel table)
    (space b c) (k : KernelData) (hk : PipeKept k kernel) :
    Walk.From PipeKept k (Files.Read.executeFile d space b c) := by
  unfold Files.Read.executeFile; repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Read.executeFile"; exact pk_readFile _ _ _ _ _ (by assumption)))

theorem pk_readTty {kernel : KernelData} {table : FileTable} (d : Files.DescriptorContext kernel table)
    (id target access space b c) (k : KernelData) (hk : PipeKept k kernel) :
    Walk.From PipeKept k (Files.Read.executeTty d id target access space b c) := by
  unfold Files.Read.executeTty; repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Read.executeTty"; exact pk_readTty _ _ _ _ _ _ _ _ (by assumption)))

/-- Copying a read's bytes out to the iovecs only stores to user memory. -/
theorem PipeKept.writeIovecBytes {k u : KernelData} {buffers : List Files.Iovec} {bytes : List UInt8}
    (ok : Files.writeIovecBytes k buffers bytes = some u) : PipeKept k u := by
  induction buffers generalizing k bytes with
  | nil =>
    simp only [Files.writeIovecBytes] at ok
    cases ok
    exact PipeKept.refl _
  | cons buffer rest ih =>
    cases bytes with
    | nil =>
      simp only [Files.writeIovecBytes] at ok
      cases ok
      exact PipeKept.refl _
    | cons b bs =>
      simp only [Files.writeIovecBytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
      obtain ⟨mid, copied, tail⟩ := ok
      exact (PipeKept.copyToUser copied).trans (ih tail)

macro_rules | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show PipeKept _ _); refine PipeKept.trans (PipeKept.writeIovecBytes (by with_reducible assumption)) ?_; refine PipeKept.same ?_; pipes_eq; done))

theorem pk_readvFile {kernel : KernelData} {table : FileTable} (d : Files.DescriptorContext kernel table)
    (space v c) (k : KernelData) (hk : PipeKept k kernel) :
    Walk.From PipeKept k (Files.Readv.executeFile d space v c) := by
  unfold Files.Readv.executeFile; repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "Readv.executeFile"; exact pk_readvFile _ _ _ _ _ (by assumption)))

theorem pk_fileOpsRead {kernel : KernelData} {table : FileTable} (d : Files.DescriptorContext kernel table)
    (space b c access) (k : KernelData) (hk : PipeKept k kernel) :
    Walk.From PipeKept k (Files.FileOperations.read d space b c access) := by
  unfold Files.FileOperations.read; repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "FileOperations.read"; exact pk_fileOpsRead _ _ _ _ _ _ (by assumption)))

theorem pk_fileOpsReadv {kernel : KernelData} {table : FileTable} (d : Files.DescriptorContext kernel table)
    (space v c) (k : KernelData) (hk : PipeKept k kernel) :
    Walk.From PipeKept k (Files.FileOperations.readv d space v c) := by
  unfold Files.FileOperations.readv; repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (pipe_head "FileOperations.readv"; exact pk_fileOpsReadv _ _ _ _ _ (by assumption)))

theorem pk_readExecute a : Walk.Act PipeKept (Files.Read.execute a) :=
  Walk.Act.of_from fun _ => by unfold Files.Read.execute; repeat' hwalk

theorem pk_readvExecute a : Walk.Act PipeKept (Files.Readv.execute a) :=
  Walk.Act.of_from fun _ => by unfold Files.Readv.execute; repeat' hwalk

end ProvableZdr.Gate.Proof.Quiet.Handlers
