import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdPeerFileIO
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdPeerDispatch
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers

/-! The four serving transfer numbers. The reached caller's descriptor classes exclude
unsupported scalar device paths. AF_VSOCK sends and receives use the held socket's remote. -/
namespace ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.PeerIO
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk Procs
open LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket Files.WriteActions
variable {watched : SocketId} {remote : LinuxUser.Socket.VsockAddress}
local notation "State" => Rows watched remote
local notation "Keeps" => Action watched remote

private theorem vsockSend (it : SocketTransfer) : Keeps (Vsock.send it) := by
  intro c l v old run
  have state := (privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdVsock
    ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.VsockTransfer.sendRow) it ⟨old.2.1,old.1⟩ run
  have both := Resume.ReadyProtocols.send it old.2.1 old.2.2 run
  exact ⟨state.2,state.1,both.2⟩

private theorem vsockReceive (it : SocketTransfer) (resuming : Bool) : Keeps (Vsock.receive it resuming) := by
  intro c l v old run
  have state := (privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdVsock
    ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.VsockTransfer.receiveRow) it resuming ⟨old.2.1,old.1⟩ run
  exact ⟨state.2,state.1,Files.vsock_receive_protocols it resuming old.2.2 run⟩

private theorem socketReceive (it addressed) : Keeps (Socket.Transfer.receive it addressed) := by
  intro c last out old ran
  unfold Socket.Transfer.receive at ran
  obtain ⟨⟨id,sock⟩, mid, got, tail⟩ := run_bind_ok ran
  obtain ⟨rfl, st, kind⟩ := Files.held_socket_protocol old.2.2 got
  dsimp only at tail
  try simp only [kind] at tail
  suffices keep : Keeps _ from keep old tail
  repeat' first | with_reducible apply vsockReceive | with_reducible apply read (Reads.errors _) | peer_io_walk

private theorem socketSend (it addressed) : Keeps (Socket.Transfer.send it addressed) := by
  intro c last out old ran
  unfold Socket.Transfer.send at ran
  obtain ⟨⟨id,sock⟩, mid, got, tail⟩ := run_bind_ok ran
  obtain ⟨rfl, st, kind⟩ := Files.held_socket_protocol old.2.2 got
  dsimp only at tail
  try simp only [kind] at tail
  suffices keep : Keeps _ from keep old tail
  repeat' first | with_reducible apply vsockSend | with_reducible apply read (Reads.errors _) | peer_io_walk

private theorem socketVector (f flags addr count writing) : Keeps (Socket.Transfer.vector f flags addr count writing) := by
  intro c last out old ran
  unfold Socket.Transfer.vector at ran
  obtain ⟨result, mid, checked, tail⟩ := run_bind_ok ran
  have eq := Reads.importIovecs _ _ checked
  have prior : State mid.kernel := eq ▸ old
  cases result with
  | failed | empty => cases tail; exact prior
  | imported iter =>
    dsimp only at tail
    split at tail
    · exact socketSend _ _ prior tail
    · exact socketReceive _ _ prior tail

private theorem driverRead {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.read? = some method) (req : TransferRequest) : Keeps (method req) := by
  cases file <;> simp only [DriverFile.read?] at found <;> cases found
  exact KernelKeeps.ret _

private theorem driverWrite {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.write? = some method) (req : TransferRequest) : Keeps (method req) := by
  cases file <;> simp only [DriverFile.write?] at found <;> cases found
  exact KernelKeeps.ret _

local macro "driver_transfer" : tactic => `(tactic|
  (unfold DriverFile.transferGap at *
   apply (show Keeps _ from ?_) (by assumption) (by assumption)
   repeat' first
     | with_reducible apply driverRead (by assumption)
     | with_reducible apply driverWrite (by assumption)
     | with_reducible apply mapped
     | with_reducible apply read (Reads.importIovecs ..)
     | peer_io_walk))

open Transfers (TransferTarget CallerTargets)

private theorem readTarget {k table} (old : State k) (d : DescriptorContext k table)
    (plain : TransferTarget d.openFile.target) (space : AddressSpace) (buf count : BitVec 64)
    (access : ReadBuffer d buf.toNat count.toNat) :
    Keeps (FileOperations.read d space buf count access) := by
  intro c last out prior ran
  unfold FileOperations.read at ran
  split at ran <;> first
    | exact readFile old d space buf count prior ran
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | exact readIterator _ _ _ _ _ prior ran
    | (cases ran; done)
    | skip
  · driver_transfer
  · split at ran
    · cases ran; exact prior
    · exact socketReceive _ _ prior ran

private theorem writeTarget {k table} (old : State k) (d : DescriptorContext k table)
    (plain : TransferTarget d.openFile.target) (space : AddressSpace) (buf count : BitVec 64)
    (access : WriteBuffer d buf.toNat count.toNat) :
    Keeps (FileOperations.write d space buf count access) := by
  intro c last out prior ran
  unfold FileOperations.write at ran
  split at ran <;> first
    | exact writeFile old d space buf count prior ran
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact pipeWriteFirst _ _ _ _ _ prior ran
    | exact socketSend _ _ prior ran
    | (cases ran; done)
    | skip
  driver_transfer

private theorem readvTarget {k table} (old : State k) (d : DescriptorContext k table) (space buf count) :
    Keeps (FileOperations.readv d space buf count) := by
  intro c last out prior ran
  unfold FileOperations.readv at ran
  split at ran <;> first
    | exact mapped _ (readvFile old d space buf count) prior ran
    | exact pipeVector _ _ _ _ _ _ prior ran
    | exact socketVector _ _ _ _ _ prior ran
    | (cases ran; done)
    | skip
  driver_transfer

private theorem writevTarget {k table} (old : State k) (d : DescriptorContext k table)
    (plain : TransferTarget d.openFile.target) (space : AddressSpace) (buf : BitVec 64) (count : BitVec 32)
    (access : WriteAccess d) :
    Keeps (FileOperations.writev d space buf count access) := by
  intro c last out prior ran
  unfold FileOperations.writev at ran
  split at ran <;> first
    | exact mapped _ (writevFile old d space buf count) prior ran
    | exact (plain.1 _ (by assumption)).elim
    | exact pipeVector _ _ _ _ _ _ prior ran
    | exact socketVector _ _ _ _ _ prior ran
    | (cases ran; done)
    | skip
  driver_transfer

private abbrev CallerRows (id : SocketId) (peer : LinuxUser.Socket.VsockAddress) (k : KernelData) :=
  Rows id peer k ∧ CallerTargets k

local notation "Inputs" => CallerRows watched remote

private theorem growInputs {k : KernelData} (old : Inputs k) (id addr n perm kind) :
    Inputs (StackGrowth.grow k id addr n perm kind) := by
  refine ⟨?_, old.2.grow id addr n perm kind⟩
  unfold StackGrowth.grow
  split <;> exact same old.1

private theorem execute {k : KernelData} {nr : BitVec 64} {raw answers cpu r} (old : Inputs k)
    (number : nr.toNat ∈ [0,1,19,20])
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : ReadParts.PeerAt r.kernel watched remote := by
  have run (op : RawArguments → SysM Outcome) (n : BitVec 64)
      (which : catalog.lookup n = some (fun a => growingStacks (op a)))
      (body : ∀ {c last : Context} {out}, Inputs c.kernel → (op raw).run c = .ok (out,last) → ReadParts.PeerAt last.kernel watched remote)
      (one : Syscalls.execute k n raw answers cpu = .ok r) : ReadParts.PeerAt r.kernel watched remote := by
    have finish {m u : KernelData} (held : ReadParts.PeerAt m watched remote) (eq : u.sockets = m.sockets) :
        ReadParts.PeerAt u watched remote := by
      simpa only [ReadParts.PeerAt, KernelData.socket?,eq] using held
    apply dispatch_framed (F := fun g => ReadParts.PeerAt g watched remote) which finish _ one
    exact fun accepted => Walk.retry_exit (P := Inputs) (Q := fun _ g => ReadParts.PeerAt g watched remote)
        (fun _ a b c d e h => growInputs h a b c d e) body old accepted
  simp only [List.mem_cons, List.not_mem_nil, or_false] at number
  rcases number with h | h | h | h <;> first
    | (rw [show nr = 0 from BitVec.eq_of_toNat_eq h] at ran
       apply run (fun a => Read.execute (.decode a)) 0 rfl _ ran)
    | (rw [show nr = 1 from BitVec.eq_of_toNat_eq h] at ran
       apply run (fun a => Write.execute (.decode a)) 1 rfl _ ran)
    | (rw [show nr = 19 from BitVec.eq_of_toNat_eq h] at ran
       apply run (fun a => Readv.execute (.decode a)) 19 rfl _ ran)
    | (rw [show nr = 20 from BitVec.eq_of_toNat_eq h] at ran
       apply run (fun a => Writev.execute (.decode a)) 20 rfl _ ran)
  all_goals
    intro c last out inputs body
    first | unfold Read.execute at body | unfold Write.execute at body
          | unfold Readv.execute at body | unfold Writev.execute at body
    have entry := Transfers.run_get_bind body
    dsimp only at entry
    obtain ⟨table, space, desc, mid, found, eq, tail⟩ := Transfers.front entry
    have prior : Inputs mid.kernel := eq ▸ inputs
    cases desc with
    | none => cases tail; exact prior.1.1
    | some d =>
      dsimp only at tail
      have plain := inputs.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
      obtain ⟨checked, next, check, act⟩ := run_bind_ok tail
      have eq' : next.kernel = mid.kernel := by
        first | exact Transfers.checkedRead _ _ _ _ check | exact Transfers.checkedWrite _ _ _ _ check
              | exact Transfers.checkedReadVector _ _ check | exact Transfers.checkedWriteVector _ _ check
      have nextInputs : Inputs next.kernel := eq' ▸ prior
      cases checked <;> dsimp only at act
      · cases act; exact nextInputs.1.1
      · first
          | exact (readTarget inputs.1 d plain space _ _ _ nextInputs.1 act).1
          | exact (writeTarget inputs.1 d plain space _ _ _ nextInputs.1 act).1
          | exact (readvTarget inputs.1 d space _ _ nextInputs.1 act).1
          | exact (writevTarget inputs.1 d plain space _ _ _ nextInputs.1 act).1


/-- Every scalar and vectored transfer of a reached caller preserves connected peers. -/
theorem dispatch {s : KernelState} {answers tid r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (number : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ConnectedSurvivors s.external r.kernel := by
  intro id peer prior _
  exact execute ⟨⟨prior,Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions,mi.sockets⟩,
    KernelFrame.callerTargets mi call⟩ number ran

end ProvableZdr.Gate.Proof.KfSigkill.ConfigFd.PeerIO
