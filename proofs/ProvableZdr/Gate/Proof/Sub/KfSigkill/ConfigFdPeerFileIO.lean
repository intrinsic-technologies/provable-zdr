import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdPeerPipe
import ProvableZdr.Gate.Proof.Machine.ProcessRegularRead

/-! File, pipe and device transfer rows from `Fields.Pid1.ResumeFacts.TransferRows`,
specialized to the session peer. Descriptor checks preserve the kernel and successful
file operations can update backing pages, offsets, and the caller's SIGXFSZ queue. -/
namespace ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.PeerIO
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk Procs
open LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket Files.WriteActions
variable {watched : SocketId} {remote : LinuxUser.Socket.VsockAddress}
local notation "State" => Rows watched remote
local notation "Keeps" => Action watched remote

theorem same {k u : KernelData} (old : State k) (tasks : u.tasks = k.tasks := by rfl)
    (groups : u.processes = k.processes := by rfl) (host : u.hostFacts = k.hostFacts := by rfl)
    (sockets : u.sockets = k.sockets := by rfl) : State u := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa only [ReadParts.PeerAt, KernelData.socket?, sockets] using old.1
  · simpa only [host] using old.2.1.root
  · simpa only [KernelData.task?, tasks] using old.2.1.init
  · simpa only [Files.defaultActions, KernelData.process?, groups] using old.2.1.actions
  · simpa only [OnlyVsockSockets, KernelData.socket?, sockets] using old.2.2

private theorem fileSize : Keeps SendSignal.sendFileSizeSignal := by
  intro c last out old ran
  unfold SendSignal.sendFileSizeSignal at ran
  obtain ⟨id, c1, cur, r1⟩ := run_bind_ok (a := getCurrent) ran
  obtain ⟨eq1, sel⟩ := run_getCurrent cur
  subst c1
  obtain ⟨t, c2, task, r2⟩ := run_bind_ok (a := getCurrentTask) r1
  obtain ⟨eq2, hit⟩ := run_getCurrentTask task
  subst c2
  obtain ⟨delivery, mid, prep, tail⟩ := run_bind_ok (a := SendSignal.prepare id t Signal.SIGXFSZ Signal.SI_USER) r2
  have eq := io_prepare_kernel (Or.inr rfl) id t Signal.SI_USER _ _ _ prep
  have prior : State mid.kernel := eq.symm ▸ old
  cases delivery with
  | dropped | fatal => cases tail; exact prior
  | queued info =>
    cases tail
    refine ⟨prior.1, ⟨prior.2.1.root, ?_, prior.2.1.actions⟩, prior.2.2⟩
    rw [Procs.task?_modifyTask]
    split
    · subst id
      cases found : mid.kernel.task? pid1 <;> simpa [found] using prior.2.1.init
    · exact prior.2.1.init

theorem readIterator (f opened id bs n) : Keeps ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator) f opened id bs n) := by
  peer_unfold_io LinuxUser.Syscalls.Pipe.readIterator
  repeat' first | with_reducible apply readPass | with_reducible apply pipeOf | peer_io_walk

theorem pipeWriteFirst (f opened id addr count) : Keeps (Pipe.write f opened id addr count) := by
  unfold Pipe.write
  repeat' first | with_reducible apply writePass | peer_io_walk

theorem pipeVector (f opened id addr count writing) :
    Keeps (Pipe.vector f opened id addr count writing) := by
  unfold Pipe.vector
  repeat' first
    | with_reducible apply read (Reads.importIovecs ..)
    | with_reducible apply writePass
    | with_reducible apply readIterator
    | peer_io_walk


private theorem offset {k : KernelData} (old : State k) (id file pos) : State (k.setOpenFileOffset id file pos) :=
  same old

private theorem fill {k : KernelData} (old : State k) (file indices) : State (k.fillHoles file indices) := by
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := State) _ _ old
  intro u ih i _
  repeat' first | exact ih | exact same ih | split

private theorem sync {k : KernelData} (old : State k) (file) : State (k.syncFile file) := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact old
  · split
    · exact same (fill old file _)
    · exact fill old file _

private theorem written {k : KernelData} (old : State k) (file pos bytes cred) :
    State ((k.writeFile file pos bytes).removeFilePrivileges file cred) := by
  apply same (k := k.writeFile file pos bytes) _
  unfold KernelData.writeFile
  repeat' first | exact old | exact same old | exact sync (same old) _ | split

private theorem stripped {k : KernelData} (old : State k) (file cred) :
    State (k.removeFilePrivileges file cred) := same old

private theorem writeEffect {k table} (old : State k) (c : Write.FileTarget.Context k table)
    (choice : Write.FileTarget.Choice k c) : State (Write.effect k (.file c) choice).kernel := by
  unfold Write.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Write.Targets `LinuxUser.Syscalls.Files.Write.FileTarget.effect))))
  repeat' (try dsimp only [Effect.returning]) <;> first
    | exact old
    | exact stripped old ..
    | exact offset (written old ..) _ _ _
    | exact written old ..
    | split

theorem writeFile {k table} (old : State k) (d : DescriptorContext k table) (space buf count) :
    Keeps (Write.executeFile d space buf count) := by
  intro c last out h ran
  obtain ⟨_, _, post⟩ := Files.WriteActions.file_kernel_result (post := fun _ => State)
    d space buf count fileSize (fun _ _ kept => kept) (fun _ _ cred => stripped old _ cred)
    (fun ctx _ _ choice => writeEffect old ctx choice) h ran
  exact post

private theorem iovecs (a : AddressSpace.Access) (bs : List Iovec) (n : Nat) : Keeps (checkIovecsAccess a bs n) := by
  induction bs generalizing n with
  | nil => exact KernelKeeps.ret _
  | cons b bs ih =>
    cases n with
    | zero => exact KernelKeeps.ret _
    | succ n =>
      simp only [checkIovecsAccess]
      repeat' first | with_reducible apply ih | peer_io_walk

private theorem writevEffect {k table} (old : State k) (c : Writev.FileTarget.Context k table)
    (choice : Writev.FileTarget.Choice k c) : State (Writev.effect k (.file c) choice).kernel := by
  unfold Writev.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Writev.Targets `LinuxUser.Syscalls.Files.Writev.FileTarget.effect))))
  repeat' (try dsimp only [Effect.returning]) <;> first
    | exact old
    | exact stripped old ..
    | exact offset (written old ..) _ _ _
    | exact written old ..
    | split

private theorem refusal {k} (old : State k) (call md cred file opened lim seals size pos n follows)
    (check : Nat → SysM Unit) (reads : ∀ i, Keeps (check i)) :
    Keeps (writeRefusal? k call md cred file opened lim seals size pos n follows check) := by
  unfold writeRefusal?
  repeat' first
    | (apply KernelKeeps.effect; exact stripped old _ _)
    | with_reducible exact reads _
    | with_reducible apply KernelKeeps.holds
    | with_reducible apply KernelKeeps.before_seal
    | with_reducible apply KernelKeeps.size_refusal_with fileSize
    | peer_io_walk

private theorem writevChoice {k table} (ctx : Writev.FileTarget.Context k table) :
    Keeps (Writev.Choice.read k (.file ctx)) := by
  unfold Writev.Choice.read Writev.FileTarget.Choice.read
  show Action watched remote (α := Writev.FileTarget.Choice k ctx) _
  unfold WriteError.read
  repeat' first | with_reducible apply KernelKeeps.holds | peer_io_walk

/-- The direct-I/O gap (lean-x86 `gapOnDirectTransfer`): a gap or nothing. -/
private theorem directGapKeeps {k : KernelData} {table : FileTable} (call : String)
    (file : FileContext k table) : Keeps (gapOnDirectTransfer call file) := by
  unfold gapOnDirectTransfer
  repeat' peer_io_walk

private theorem peekAnswerKeeps : Keeps peekAnswer? := by
  unfold peekAnswer?
  repeat' peer_io_walk

private theorem writeErrorKeeps (error : Errno) : Keeps (WriteError.read error) := by
  unfold WriteError.read
  repeat' peer_io_walk

/-- The refusal of a write to an immutable file (lean-x86 `immutableRefusal?`). -/
private theorem immutableKeeps (call : String) (metadata : FileMetadata) :
    Keeps (immutableRefusal? call metadata) := by
  unfold immutableRefusal?
  repeat' first
    | with_reducible exact peekAnswerKeeps
    | with_reducible apply writeErrorKeeps
    | peer_io_walk

theorem writevFile {k table} (old : State k) (d : DescriptorContext k table) (space addr n) :
    Keeps (Writev.executeFile d space addr n) := by
  unfold Writev.executeFile requireUnsealedWrite WriteIovecKnownContext.refusal?
  repeat' first
    | with_reducible exact KernelKeeps.effect (writevEffect old _ _)
    | (with_reducible apply refusal old; intro _; apply iovecs)
    | with_reducible apply writevChoice
    | with_reducible apply KernelKeeps.limit
    | with_reducible apply KernelKeeps.size_refusal_with fileSize
    | with_reducible apply Files.WriteActions.device
    | with_reducible apply read (Reads.importIovecs ..)
    | with_reducible apply directGapKeeps
    | with_reducible apply immutableKeeps
    | peer_io_walk

theorem mapped {α β} (f : α → β) {a : SysM α} (kept : Keeps a) : Keeps (f <$> a) :=
  (privconst% ProvableZdr.Gate.Proof.Files.WriteActionHandler ProvableZdr.Gate.Proof.Files.WriteActions.mapped) f kept

private theorem readChoice (call pos k ctx regular) : Keeps (readTransferChoice call pos k ctx regular) := by
  unfold readTransferChoice
  repeat' peer_io_walk

private theorem readEffect {k table} (old : State k) (ctx : Read.FileTarget.Context k table)
    (choice : Read.FileTarget.Choice k ctx) : Keeps (Read.effect k (.file ctx) choice) := by
  unfold Read.effect
  dsimp only
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Read.Targets `LinuxUser.Syscalls.Files.Read.FileTarget.effect))))
  repeat' first
    | (apply KernelKeeps.effect; exact offset (memory old (.copy (by assumption))) _ _ _)
    | (apply KernelKeeps.effect; exact memory old (.copy (by assumption)))
    | peer_io_walk

theorem readFile {k table} (old : State k) (d : DescriptorContext k table) (space buf count) :
    Keeps (Read.executeFile d space buf count) := by
  unfold Read.executeFile ReadRegularContext.checkDestination
  repeat' first
    | with_reducible apply mapped
    | with_reducible apply readEffect old
    | with_reducible apply Files.WriteActions.device
    | with_reducible apply readChoice
    | with_reducible apply directGapKeeps
    | peer_io_walk

private theorem readvChoice {k table} (ctx : Readv.Context k table) (regular) :
    Keeps (Readv.Choice.read k ctx regular) := by
  unfold Readv.Choice.read
  repeat' peer_io_walk

private theorem readvEffect {k table} (old : State k) (ctx : Readv.Context k table)
    (choice : Readv.Choice k ctx) : Keeps (Readv.effect k ctx choice) := by
  unfold Readv.effect
  repeat' first
    | (apply KernelKeeps.effect; exact offset (memory old (.iovecs (by assumption))) _ _ _)
    | (apply KernelKeeps.effect; exact memory old (.iovecs (by assumption)))
    | peer_io_walk

theorem readvFile {k table} (old : State k) (d : DescriptorContext k table) (space buf count) :
    Keeps (Readv.executeFile d space buf count) := by
  unfold Readv.executeFile ReadIovecRegularContext.checkDestination
  repeat' first
    | with_reducible apply readvEffect old
    | with_reducible apply read (Reads.importIovecs ..)
    | with_reducible apply Files.WriteActions.device
    | with_reducible apply iovecs
    | with_reducible apply readvChoice
    | with_reducible apply directGapKeeps
    | peer_io_walk


end ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.PeerIO
