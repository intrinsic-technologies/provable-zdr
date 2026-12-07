import ProvableZdr.Spec.Gate.Session
import ProvableZdr.Spec.Llama2c.Statements

namespace ProvableZdr.Spec.Gate
open LinuxUser LinuxUserPrelude

abbrev pid1 := ProcessId.namespaceInit.leaderTid

structure Edge where
  before : KernelState
  decision : Decision
  after : KernelState
  events : List Event

structure Trace where
  edges : List Edge
  gap : Option Gap

/-- Keep state transitions including fork, child exit, and later children. A rejection
has no successor. An environment gap is recorded distinctly from every modeled failure. -/
def trace (s : KernelState) : List Decision → Trace
  | [] => ⟨[], none⟩
  | d :: ds =>
    match Engine.step P s d with
    | .reject => ⟨[], none⟩
    | .gap g => ⟨[], some g⟩
    | .brokenInvariant why => ⟨[], some (.feature why)⟩
    | .next s' es =>
      let rest := trace s' ds
      ⟨⟨s, d, s', es⟩ :: rest.edges, rest.gap⟩

def Edge.actor (e : Edge) : Option Tid :=
  match e.decision with
  | .resume t _ | .schedule t => some t
  | .reply _ | .run _ => e.before.external.current
  | _ => none

structure Call where
  tid : Tid
  nr : Nat
  args : Syscalls.RawArguments
  result : Option Int

/-- A write may emit transport events even if its call is still blocked. Its return
register is used for reads and getrandom only after the call actually completes. -/
def Edge.call (e : Edge) : Option Call := do
  let (tid, entry) ← match e.decision with
    | .reply _ => do
      let tid ← e.before.external.current
      let caller ← e.before.external.pendingSyscall? tid
      pure (tid, caller.entry)
    | .resume tid _ => do
      let t ← e.before.external.task? tid
      let .blocked entry _ := t.phase | none
      pure (tid, entry)
    | _ => none
  let result : Option (BitVec 64) := do
    let t ← e.after.external.task? tid
    match t.phase with
    | .user => return (Machine.ThreadContext.capture e.after).get .rax
    | .parked ctx => return ctx.get .rax
    | _ => none
  return ⟨tid, (Engine.syscallNumber entry.context).toNat, Engine.syscallArguments entry.context,
    result.map BitVec.toInt⟩

/-- read/write take an unsigned 32-bit fd. A resumed transfer retains its original open description. -/
def Edge.callFile (e : Edge) (c : Call) : Option OpenFile := do
  match e.decision with
  | .resume tid _ =>
    let task ← e.before.external.task? tid
    let wait ← task.heldWait
    let held ← wait.references.head?
    e.before.external.openFiles.openFiles.get? held
  | _ => descriptorFile? e.before c.tid (c.args.arg1.setWidth 32).toNat

def memory (s : KernelState) (tid : Tid) (addr n : Nat) : Option ByteArray := do
  let t ← s.external.task? tid
  let space ← s.external.space? t.space
  let bytes := (space.readPrefix s.external.backing .read addr n).bytes
  guard (bytes.length == n)
  return octets bytes

def little (b : ByteArray) := b.toList.foldr (fun x n => x.toNat + 256 * n) 0

inductive SocketOp
  | connect (id cid port : Nat) (toHost : Bool)
  | stream (id : Nat) (bytes : ByteArray)
  | close (id : Nat)
  | shutdown (id : Nat)
  | other
  deriving BEq

structure VsockAPI where
  socketId : OpenFile → Option Nat
  output : Event → Option SocketOp
  peer : KernelState → OpenFile → Option (Nat × Nat)
  configure : Loader.Configuration → Loader.Configuration

/-- Direct AF_VSOCK transport binding on the integrated LinuxUser pin. -/
def vsockAPI : Option VsockAPI := some {
      socketId := fun f => match f.target with | .socket id => some id | _ => none
      output := fun e => match e with
        | .socketOutput id op => some (match op with
          | .vsockConnect peer => .connect id peer.cid.toNat peer.port.toNat peer.toHost
          | .stream bs => .stream id (octets bs)
          | .vsockClose => .close id
          | .vsockShutdown .. => .shutdown id)
        | _ => none
      peer := fun s f => do
        let .socket id := f.target | none
        let sock ← s.external.socket? id
        let .connected remote _ ← sock.vsockState? | none
        return (remote.cid.toNat, remote.port.toNat)
      /- The pin records no host fact for AF_VSOCK: whether the family is registered is the
      environment's answer to a `socket` call made while no socket is open
      (`Syscalls.Socket.Create.setupErrnos`), so there is nothing to configure. -/
      configure := fun cfg => cfg }

/-- The kernel's exec of `/init` (`Loader.loadInit`): the arguments after the path, the boot options
that reach the environment as `(name, value)` pairs, the configuration, what the boot hands init, and
the loader's choices. -/
abbrev InitLoader := Machine.Platform → Loader.Executable → List (List UInt8) →
  List (List UInt8 × List UInt8) → Loader.Configuration → Loader.Inherited → Loader.Choice →
  Except Loader.Failure KernelState

def initLoaderAPI : Option InitLoader := some Loader.loadInit

structure NsmAPI where
  isDevice : OpenFile → Bool
  configure : Nat → Loader.Configuration → Loader.Configuration
  validMinor : Nat → Bool
  /-- Requests actually submitted to the device and raw replies actually copied out. -/
  observe : Edge → List ByteArray × List ByteArray

/-- The driver log includes failed submissions. A response also requires a successful copy
from the accepted device answer into the disjoint response region recorded in nsm_raw. -/
def nsmAPI : Option NsmAPI := some {
      isDevice := fun f => f.target == OpenTarget.driver (DriverFile.nsm 2)
      configure := fun minor cfg => {cfg with host := {cfg.host with nsmMinor := some minor}}
      validMinor := Driver.validDynamicMinor
      observe := fun e =>
        let reqs := (e.after.external.drivers.nsmRequests.extract
          e.before.external.drivers.nsmRequests.size
          e.after.external.drivers.nsmRequests.size).toList.map octets
        let reply := do
          guard (!reqs.isEmpty)
          let .reply answers := e.decision | none
          let c ← e.call
          guard (c.tid == pid1 && c.nr == 16 && c.args.arg2.setWidth 32 == Nsm.NSM_IOCTL_RAW.setWidth 32 && c.result == some 0)
          let f ← e.callFile c
          guard (f.target == OpenTarget.driver (DriverFile.nsm 2))
          let raw ← memory e.before pid1 c.args.arg3.toNat 32
          let copied ← memory e.after pid1 c.args.arg3.toNat 32
          let addr := little (raw.extract 16 24)
          let bs ← answers.findSome? fun
            | Syscalls.Answer.bytes bs => some (octets bs)
            | _ => none
          guard (little (copied.extract 24 32) == bs.size && bs.size ≤ little (raw.extract 24 32))
          guard (addr + bs.size ≤ c.args.arg3.toNat || c.args.arg3.toNat + 32 ≤ addr)
          guard ((← memory e.after pid1 addr bs.size) == bs)
          return bs
        (reqs, reply.toList) }

structure Model where
  vsock : VsockAPI
  nsm : NsmAPI
  loadInit : InitLoader

def installedModel : Option Model :=
  match vsockAPI, nsmAPI, initLoaderAPI with
  | some vsock, some nsm, some loader => some ⟨vsock, nsm, loader⟩
  | _, _, _ => none

structure BootInput where
  /-- What the boot passes to `/init` after its path (`argv` is `"/init" :: arguments`). -/
  arguments : List (List UInt8)
  /-- The boot options that reach init's environment, as `(name, value)`; the kernel's `HOME=/` and
  `TERM=linux` come first (`Loader.initEnvironment`). -/
  environmentOptions : List (List UInt8 × List UInt8)
  limits : ResourceLimits
  choice : Loader.Choice
  minor : Nat
  nrOpen : BitVec 64 := linuxNrOpen

/-- The measured QEMU minor. A boot on AWS supplies its own measured minor to BootInput. -/
def BootInput.qemu (arguments : List (List UInt8)) (environmentOptions : List (List UInt8 × List UInt8))
    (limits : ResourceLimits) (choice : Loader.Choice) : BootInput :=
  ⟨arguments, environmentOptions, limits, choice, 256, linuxNrOpen⟩

def qemuBoot : BootInput :=
  BootInput.qemu [] [] ResourceLimits.unlimited
    ⟨Loader.taskSize, 0, false, 0, List.replicate 16 0, 0, none⟩

def sBoot (model : Model) (gate : Prelude.Bytes.Chunked) (b : BootInput) :
    Option KernelState := do
  let root := bootRoot gate b.minor
  let image ← (readExecutable gate).toOption
  let inherited : Loader.Inherited :=
    { fileSystem := root.tree, backing := root.backing
      fsContext := {umask := 0o022, currentDirectory := 0}, limits := b.limits,
      descriptorCeiling := .known b.nrOpen}
  (model.loadInit P image b.arguments b.environmentOptions
    (model.nsm.configure b.minor (model.vsock.configure (deployLaunch 0 []).toConfiguration))
    inherited b.choice).toOption

def BootOk (model : Model) (gate : Prelude.Bytes.Chunked) (b : BootInput) : Prop :=
  (sBoot model gate b).isSome = true ∧ model.nsm.validMinor b.minor = true ∧
  b.nrOpen = linuxNrOpen ∧ ∃ image, readExecutable gate = .ok image ∧ b.choice.Possible image

def vsockOut (api : VsockAPI) (tr : Trace) : List (Option Tid × SocketOp) :=
  tr.edges.flatMap fun e => (e.events.filterMap api.output).map (e.actor, ·)

structure Channels where
  active : List (Nat × Nat) := []
  session : ByteArray := .empty
  heartbeat : ByteArray := .empty
  valid : Bool := true
  connects : List Nat := []

def channels (ops : List (Option Tid × SocketOp)) : Channels := ops.foldl (init := {}) fun s (t, op) =>
  let invalid := {s with valid := false}
  match op with
  | .connect id cid port toHost =>
    if t != some pid1 || cid != 3 || toHost || (s.active.lookup id).isSome then invalid else
    {s with active := (id,port)::s.active, connects := s.connects ++ [port]}
  | .stream id bs =>
    if t != some pid1 then invalid else match s.active.lookup id with
    | some 9000 => {s with heartbeat := s.heartbeat ++ bs}
    | some 5000 => {s with session := s.session ++ bs}
    | _ => invalid
  | .close id =>
    if t == some pid1 && (s.active.lookup id).isSome then
      {s with active := s.active.filter fun p => p.1 != id} else invalid
  | .shutdown _ | .other => invalid

/-- Parse complete records. The unused suffix starts at the first partial or invalid header. -/
def records (bytes : ByteArray) : List Frame := go (bytes.size / 8) 0
where
  go : Nat → Nat → List Frame
    | 0, _ => []
    | fuel+1, pos => Id.run do
      if pos+8 > bytes.size || bytes.extract pos (pos+3) != "ZG1".toUTF8 then return []
      let n := Hpke.fromBE (bytes.extract (pos+4) (pos+8))
      if pos+8+n > bytes.size then return []
      return ⟨bytes[pos+3]!, bytes.extract (pos+8) (pos+8+n)⟩ :: go fuel (pos+8+n)

def sessionFrames (api : VsockAPI) (tr : Trace) := records (channels (vsockOut api tr)).session

structure Received where
  frames : List Frame
  draws : List ByteArray
  nsm : List ByteArray
  stdout : List (Tid × ByteArray)
  endings : List (ProcessId × ExitStatus)

def returnedBytes (e : Edge) (c : Call) (addr : BitVec 64) : Option ByteArray := do
  let n ← c.result
  guard (n ≥ 0)
  memory e.after c.tid addr.toNat n.toNat

def received (model : Model) (tr : Trace) : Received :=
  let reads := tr.edges.filterMap fun e => do
    let c ← e.call
    guard (c.tid == pid1 && c.nr == 0)
    let f ← e.callFile c
    guard (model.vsock.peer e.before f == some (3,5000))
    returnedBytes e c c.args.arg2
  let draws := tr.edges.filterMap fun e => do
    let c ← e.call
    guard (c.tid == pid1 && c.nr == 318)
    returnedBytes e c c.args.arg1
  let output := tr.edges.filterMap fun e => do
    let tid ← e.actor
    guard (tid != pid1)
    let f ← descriptorFile? e.before tid 1
    let .pipe id := f.target | none
    let old := Llama2c.pipeBytes e.before id
    let delta := (Llama2c.pipeBytes e.after id).drop old.length
    guard (!delta.isEmpty)
    return (tid, octets delta)
  ⟨records (reads.foldl (· ++ ·) .empty), draws, tr.edges.flatMap (fun e => (model.nsm.observe e).2),
    output, tr.edges.flatMap fun e => e.events.filterMap fun
      | .exit pid st => some (pid, st)
      | _ => none⟩

def nsmRequests (model : Model) (tr : Trace) := tr.edges.flatMap fun e => (model.nsm.observe e).1

end ProvableZdr.Spec.Gate
