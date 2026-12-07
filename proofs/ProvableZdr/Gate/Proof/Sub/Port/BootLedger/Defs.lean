import ProvableZdr.Gate.Contracts.Boot.RecordPrefix
import ProvableZdr.Gate.Proof.Sub.Kept.Row

/-! # The boot ledger (an `InvariantExtra` component)

`BootLedger h s`: while the trace is still in the boot prefix (`siteAt h s = .boot`), PID 1 is the
only task, the monitor is still in the attestation phase, and every position PID 1 occupies
satisfies its boot row. A position is the live context while PID 1 is selected, its parked context,
or the issuing `SYSCALL` of an outstanding call, as in `Pid1Table`. Rows are keyed by the PC and
the call chain (`callers h`, the CALL PCs of `callStack h`, innermost first). A row names the
socket-protocol `Stage` (the exact socket history and channel record), the boot descriptors
(marker, socket and its peer) and the few registers and stack bytes that carry them between
calls. PCs on a failure path (one that only returns to `gate_stop`) have the row `True`.

After boot (`siteAt h s ≠ .boot`) the ledger is vacuous. In particular `gate_stop` (0x400083) and
the first framed read (0x400b5d) enter the cleanup and read sites, which ends the boot prefix.

Lemma `bootLedger_init` is the boot case, and `bootLedger_step` covers each accepted edge. The
step takes the source components it uses explicitly, so the single induction in `InvariantExtra`
calls it without a cycle. This module sits below `Machine/Extra.lean`. -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup

/-! ## Socket-protocol stages -/

/-- The socket-protocol stage of the boot prefix. -/
inductive Stage where
  /-- No socket acquired yet. -/
  | fresh
  /-- The heartbeat socket `id` is acquired and unconnected. -/
  | created (id : Nat)
  /-- The heartbeat socket is connected to port 9000 and nothing is sent. -/
  | connected (id : Nat)
  /-- The byte 0xb7 is sent. -/
  | sent (id : Nat)
  /-- One byte `byte` has been received back. -/
  | echoed (id : Nat) (byte : UInt8)
  /-- The heartbeat socket is closed after a 0xb7 echo. -/
  | closed
  /-- The session socket `id` is acquired and unconnected. -/
  | session (id : Nat)
  /-- The session socket is connected to port 5000. -/
  | sessionConnected (id : Nat)

/-- The socket history a stage denotes. -/
def Stage.sockets : Stage → SocketHistory
  | .fresh => {}
  | .created id => { creations := 1, live := some id }
  | .connected id => { creations := 1, live := some id, connected := true }
  | .sent id =>
    { creations := 1, live := some id, connected := true,
      heartbeatWritten := octets [0xb7] }
  | .echoed id b =>
    { creations := 1, live := some id, connected := true,
      heartbeatWritten := octets [0xb7], echo := octets [b] }
  | .closed =>
    { creations := 1, heartbeatWritten := octets [0xb7], echo := octets [0xb7],
      heartbeatClosed := true }
  | .session id =>
    { creations := 2, live := some id, heartbeatWritten := octets [0xb7],
      echo := octets [0xb7], heartbeatClosed := true }
  | .sessionConnected id =>
    { creations := 2, live := some id, connected := true,
      heartbeatWritten := octets [0xb7], echo := octets [0xb7], heartbeatClosed := true }

/-- The channel record a stage denotes. The session stream is empty throughout boot. -/
def Stage.channels : Stage → Channels
  | .fresh | .created _ => {}
  | .connected id => { active := [(id, 9000)], connects := [9000] }
  | .sent id | .echoed id _ =>
    { active := [(id, 9000)], connects := [9000],
      heartbeat := octets [0xb7] }
  | .closed | .session _ => { connects := [9000], heartbeat := octets [0xb7] }
  | .sessionConnected id =>
    { active := [(id, 5000)], connects := [9000, 5000],
      heartbeat := octets [0xb7] }

/-- The number of successful socket acquisitions a stage has made. -/
def Stage.acquired : Stage → Nat
  | .fresh => 0
  | .created _ | .connected _ | .sent _ | .echoed _ _ | .closed => 1
  | .session _ | .sessionConnected _ => 2

/-- The history is at stage `st`: its socket history, channels and successful `socket` count. -/
def Stage.Holds (st : Stage) (h : List Edge) : Prop :=
  socketHistory installed (history h) = st.sockets ∧
    Spec.Gate.channels (vsockOut installed.vsock (history h)) = st.channels ∧
    (h.filter fun e => e.call.any fun c => c.nr == 41 && c.result.any (· ≥ 0)).length = st.acquired

/-! ## Boot descriptors, registers and stack bytes -/

/-- Every PID-1 descriptor is the boot marker (`/.zdr-eif`, inode 6). Holds from boot until the
NSM open, whatever the marker `open`, `read` and `close` return. -/
def MarkerOnly (s : KernelState) : Prop :=
  ∀ n f, descriptorFile? s pid1 n = some f → f.target = .file 6

/-- Descriptor `fd` of PID 1 is the VSOCK socket `id`. -/
def SockFd (s : KernelState) (fd id : Nat) : Prop :=
  (descriptorFile? s pid1 fd).bind installed.vsock.socketId = some id

/-- Descriptor `fd` of PID 1 is a socket that can only reach the heartbeat endpoint (CID 3, port
9000): any connected peer is it, and so is the target of a pending connect. The weak form survives
a peer reset, and every VSOCK transition keeps it (`.connecting p` → `.connected p` or failed). -/
def PeerFd (s : KernelState) (fd : Nat) (port : Nat := 9000) : Prop :=
  (∀ f, descriptorFile? s pid1 fd = some f → ∀ p, installed.vsock.peer s f = some p →
    p = (3, port)) ∧
  ∀ f, descriptorFile? s pid1 fd = some f → ∀ sock peer,
    s.external.socketForTarget? f.target = some sock → sock.vsockState? = some (.connecting peer) →
      (peer.cid.toNat, peer.port.toNat) = (3, port)

/-- The connect wrapper's blocked alternative (now the same fact as `PeerFd`). -/
abbrev TargetFd (s : KernelState) (fd : Nat) : Prop := PeerFd s fd

theorem vsock_peer_eq (s : KernelState) (f : OpenFile) :
    installed.vsock.peer s f = (do
      let sock ← s.external.socketForTarget? f.target
      let .connected remote _ ← sock.vsockState? | none
      return (remote.cid.toNat, remote.port.toNat)) := LinuxLemmas.peer_eq s f

/-- `PeerFd` depends only on PID 1's descriptor and the socket objects. -/
theorem PeerFd.transport {s u : KernelState} {fd port : Nat}
    (fds : descriptorFile? u pid1 fd = descriptorFile? s pid1 fd)
    (socks : ∀ t, u.external.socketForTarget? t = s.external.socketForTarget? t)
    (old : PeerFd s fd port) : PeerFd u fd port := by
  refine ⟨fun f found p hp => old.1 f (fds ▸ found) p ?_,
    fun f found sock peer hs hv => old.2 f (fds ▸ found) sock peer ((socks _).symm.trans hs) hv⟩
  rw [vsock_peer_eq, socks, ← vsock_peer_eq] at hp
  exact hp

/-- A PID-1 BSS byte address (the stack lies in the BSS). -/
abbrev BssByte (addr : Nat) : Prop := 0x408000 ≤ addr ∧ addr - 0x408000 < 0x14c728

/-- The 16 bytes of the `sockaddr_vm` that `boot::connect` builds: family 40, port, CID 3. -/
def sockaddrBytes (port : Nat) : List UInt8 :=
  ([0x28, 0, 0, 0] : List UInt8) ++ (List.range 4).map (fun k => UInt8.ofNat (port >>> (8 * k))) ++
    ([3, 0, 0, 0, 0, 0, 0, 0] : List UInt8)

/-- The first `n` bytes of that `sockaddr_vm` are at `addr` (stores at 0x400525/0x40052d/0x400531
complete 4, 8 and 16 bytes). -/
def SockaddrPart (s : KernelState) (addr port n : Nat) : Prop :=
  ∀ j < n, Control.gateByte s (addr + j) = (sockaddrBytes port)[j]?

/-- The register value as a natural number. -/
abbrev reg (ctx : ThreadContext) (r : X86.Syntax.Reg) : Nat := (ctx.get r).toNat

/-- The low 32 bits of a register. -/
abbrev reg32 (ctx : ThreadContext) (r : X86.Syntax.Reg) : Nat := (ctx.get r).toNat % 2^32

/-- A newly installed VSOCK socket has yet to enter the connecting protocol state. -/
def FreshSocket (k : KernelData) (id : Nat) : Prop :=
  ∃ sock, k.socket? id = some sock ∧ sock.protocolState = .vsock .unconnected

theorem FreshSocket.transport {s u : KernelState} {id} (old : FreshSocket s.external id)
    (socks : ∀ t, u.external.socketForTarget? t = s.external.socketForTarget? t) :
    FreshSocket u.external id := by
  obtain ⟨sock,found,proto⟩ := old
  exact ⟨sock,(socks (.socket id)).trans found,proto⟩

/-- The descriptor resolves to an established VSOCK connection to the named host port. -/
def LivePeerFd (s : KernelState) (fd port : Nat) : Prop :=
  ∃ file id, descriptorFile? s pid1 fd = some file ∧ file.target = .socket id ∧
    installed.vsock.peer s file = some (3, port)

theorem LivePeerFd.transport {s u : KernelState} {fd port}
    (fds : descriptorFile? u pid1 fd = descriptorFile? s pid1 fd)
    (sockets : ∀ t, u.external.socketForTarget? t = s.external.socketForTarget? t)
    (old : LivePeerFd s fd port) : LivePeerFd u fd port := by
  obtain ⟨f,id,opened,target,peer⟩ := old
  refine ⟨f,id,fds.trans opened,target,?_⟩
  rwa [vsock_peer_eq,sockets,← vsock_peer_eq]

/-- A successful heartbeat connect witnesses the actual peer through the send, echo and close. -/
def Stage.heartbeatPeer (st : Stage) (s : KernelState) (fd : Nat) : Prop :=
  match st with
  | .connected _ | .sent _ | .echoed _ _ => PeerFd s fd ∧ LivePeerFd s fd 9000
  | _ => PeerFd s fd

theorem Stage.heartbeatPeer_transport (st : Stage) {s u : KernelState} {fd}
    (peer : PeerFd s fd → PeerFd u fd) (live : LivePeerFd s fd 9000 → LivePeerFd u fd 9000) :
    st.heartbeatPeer s fd → st.heartbeatPeer u fd := by
  cases st <;> first | exact peer | exact And.imp peer live

/-- The socket stage with the live heartbeat socket at descriptor `fd`, connected to port 9000. -/
def HeartbeatAt (st : Nat → Stage) (h : List Edge) (s : KernelState) (fd : Nat) : Prop :=
  ∃ id, (st id).Holds h ∧ SockFd s fd id ∧ (st id).heartbeatPeer s fd

/-- The status flags at a conditional jump with condition code `cc` take it exactly when `P`.
Only the eight branches the protocol depends on carry this fact (0x400523, 0x400588, 0x40058e,
0x4005b4, 0x4005bf, 0x4005c6, 0x400aae, 0x400abe); the others have rows that hold on both arms. -/
def Branch (ctx : ThreadContext) (cc : BitVec 4) (P : Prop) : Prop :=
  X86Proofs.condHolds cc (X86Proofs.StatusFlags.ofRFLAGS ctx.RFLAGS) = true ↔ P

/-- `-4` (EINTR) as a 64-bit return value. -/
abbrev eintr : BitVec 64 := 0xfffffffffffffffc

/-! ## Rows -/

/-- How PID 1 occupies a position: running (selected or parked) at it, or inside the call issued
there (`blocked` when the call has blocked). A blocked `write` or `connect` may already have
emitted its packet, so those rows admit the post-call stage in call mode. -/
inductive Mode where
  | running
  | inCall (blocked : Bool)

/-- A blocked call (its `connect` no longer reads the address). -/
def Mode.blocked? : Mode → Bool
  | .inCall b => b
  | .running => false

/-- The CALL PCs of the call chain, innermost first. -/
noncomputable def callers (h : List Edge) : List Nat :=
  (callStack h).map fun f => f.edge.before.RIP.toNat

/-- Rows of `_start` (no caller). `0x40000f` follows a failed `gate_main`. -/
def entryRow (h : List Edge) (s : KernelState) (ctx : ThreadContext) : Prop :=
  let pc := ctx.RIP.toNat
  if pc ≤ 0x40000a then Stage.fresh.Holds h ∧ MarkerOnly s
  else pc = 0x40000f

/-- An established session socket in the named register's descriptor slot. -/
def SessionAt (h : List Edge) (s : KernelState) (fd : Nat) : Prop :=
  ∃ id, (Stage.sessionConnected id).Holds h ∧ SockFd s fd id ∧ LivePeerFd s fd 5000

theorem SessionAt.transport {h h' : List Edge} {s u : KernelState} {fd : Nat}
    (stage : ∀ id, (Stage.sessionConnected id).Holds h → (Stage.sessionConnected id).Holds h')
    (sock : ∀ id, SockFd s fd id → SockFd u fd id)
    (peer : LivePeerFd s fd 5000 → LivePeerFd u fd 5000) (old : SessionAt h s fd) : SessionAt h' u fd :=
  let ⟨id, st, slot, live⟩ := old
  ⟨id, stage id st, sock id slot, peer live⟩

/-- Rows of `gate_main` (caller `_start` at 0x40000a). The marker part keeps only `MarkerOnly`,
which holds on both arms of every marker check, up to the NSM `open` (whose EINTR retry re-enters
0x400a88 with the NSM descriptor possibly installed); `0x4009a6..0x4009b4` is the failure
epilogue. -/
def mainRow (h : List Edge) (s : KernelState) (ctx : ThreadContext) : Prop :=
  let pc := ctx.RIP.toNat
  let rax := ctx.get .rax
  if pc < 0x400980 then False
  else if 0x4009a6 ≤ pc ∧ pc ≤ 0x4009b4 then True
  else if pc < 0x400a88 then Stage.fresh.Holds h ∧ MarkerOnly s
  else if pc ≤ 0x400aa7 then Stage.fresh.Holds h ∧ (pc = 0x400aa7 → reg32 ctx .rdi = 9000)
  else if pc ≤ 0x400aae then
    (rax.getLsbD 0 = false → HeartbeatAt .connected h s (reg ctx .rdx)) ∧
    (pc = 0x400aae → Branch ctx 5 (rax.getLsbD 0 = true))
  else if pc ≤ 0x400ab7 then
    HeartbeatAt .connected h s (if pc = 0x400ab4 then reg ctx .rdx else reg ctx .rdi)
  else if pc ≤ 0x400abe then
    (rax.toNat % 256 = 0 → Stage.closed.Holds h) ∧
    (pc = 0x400abe → Branch ctx 5 (rax.toNat % 256 ≠ 0))
  else if pc ≤ 0x400ac9 then Stage.closed.Holds h ∧ (pc = 0x400ac9 → reg32 ctx .rdi = 5000)
  else pc ≤ 0x400b56 ∧
    (if pc ≤ 0x400ad2 then
      (rax ≠ 1 → SessionAt h s (reg32 ctx .rdx)) ∧ (pc = 0x400ad2 → Branch ctx 4 (rax = 1))
    else SessionAt h s (reg32 ctx (if pc = 0x400ad8 then .rdx else .r15)))

/-- The first connection targets the heartbeat port. The second returns an established session socket. -/
def ConnectPeer (second : Bool) (s : KernelState) (fd : Nat) : Prop :=
  (second = false → PeerFd s fd ∧ LivePeerFd s fd 9000) ∧ (second = true → LivePeerFd s fd 5000)

theorem ConnectPeer.transport {s u : KernelState} {second fd}
    (peer : PeerFd s fd → PeerFd u fd) (live : ∀ port, LivePeerFd s fd port → LivePeerFd u fd port)
    (old : ConnectPeer second s fd) : ConnectPeer second u fd :=
  ⟨fun h => ⟨peer (old.1 h).1, live 9000 (old.1 h).2⟩, fun h => live 5000 (old.2 h)⟩

def ConnectCode (value : BitVec 64) : Prop := value = 0 ∨ value = 1

/-- Rows of `boot::connect` (0x400510), called at 0x400aa7 (port 9000) or 0x400ac9 (port 5000). -/
def connectRow (second : Bool) (h : List Edge) (s : KernelState) (ctx : ThreadContext) : Prop :=
  let pc := ctx.RIP.toNat
  let rax := ctx.get .rax
  let port := if second then 5000 else 9000
  let before : Stage := if second then .closed else .fresh
  let made : Nat → Stage := if second then .session else .created
  let joined : Nat → Stage := if second then .sessionConnected else .connected
  let peer := ConnectPeer second s
  if pc < 0x400510 then False
  else if pc ≤ 0x400516 then before.Holds h ∧ reg32 ctx .rdi = port
  else if pc = 0x400518 then before.Holds h ∧ reg32 ctx .rbp = port
  else if pc ≤ 0x400523 then reg32 ctx .rbp = port ∧ (0x400520 ≤ pc → reg ctx .rbx = rax.toNat) ∧
      (rax.msb = false → ∃ id, (made id).Holds h ∧ SockFd s rax.toNat id ∧ FreshSocket s.external id) ∧
      (pc = 0x400523 → Branch ctx 8 (rax.msb = true))
  else if pc ≤ 0x400542 then reg32 ctx .rbp = port ∧
      (∃ id, (made id).Holds h ∧ SockFd s (reg ctx .rbx) id ∧ FreshSocket s.external id) ∧
      SockaddrPart s (reg ctx .rsp + 8) port
        (if pc = 0x400525 then 0 else if pc = 0x40052d then 4 else if pc = 0x400531 then 8 else 16) ∧
      (0x40053f ≤ pc → reg ctx .rsi = reg ctx .rsp + 8) ∧ (pc = 0x400542 → reg ctx .rdi = reg ctx .rbx)
  else if pc ≤ 0x40054b then ∃ id, SockFd s (reg ctx .rbx) id ∧
      ((if pc = 0x400547 then rax.msb = false else rax.getLsbD 0 = false) →
        (joined id).Holds h ∧ peer (reg ctx .rbx)) ∧ (pc = 0x40054b → ConnectCode rax)
  else if pc = 0x40054d then True
  else if pc ≤ 0x40055b then
    let fd := if pc = 0x400552 then reg ctx .rbx else reg ctx .rdx
    (rax.getLsbD 0 = false → ∃ id, (joined id).Holds h ∧ SockFd s fd id ∧ peer fd) ∧ ConnectCode rax
  else False

/-- Rows of `boot::heartbeat` (0x400560, caller 0x400ab7). The result checks after `write`, `read`
and the echo byte are the protocol branches. `0x4005dc` sets the failure result. -/
def heartbeatRow (h : List Edge) (s : KernelState) (ctx : ThreadContext) : Prop :=
  let pc := ctx.RIP.toNat
  let rax := ctx.get .rax
  let rcx := ctx.get .rcx
  let fd := if pc ≤ 0x400564 then reg ctx .rdi else reg ctx .rbx
  let echoed := fun b => HeartbeatAt (fun id => .echoed id b) h s fd
  if pc < 0x400560 then False
  else if pc ≤ 0x40057f then HeartbeatAt .connected h s fd ∧
      (0x400575 ≤ pc → reg ctx .rdx = 1) ∧ (0x400578 ≤ pc → reg ctx .rdi = reg ctx .rbx) ∧
      (pc = 0x40057f → reg ctx .rsi = 0x40714e)
  else if pc ≤ 0x40058e then
    (rax = eintr → HeartbeatAt .connected h s fd) ∧ (rax = 1 → HeartbeatAt .sent h s fd) ∧
    (pc = 0x400588 → Branch ctx 4 (rax = eintr)) ∧ (pc = 0x40058e → Branch ctx 5 (rax ≠ 1))
  else if pc ≤ 0x4005ab then HeartbeatAt .sent h s fd ∧
      (0x40059a ≤ pc → reg ctx .r14 = reg ctx .rsp + 7) ∧ (0x4005a5 ≤ pc → reg ctx .rdx = 1) ∧
      (0x4005a8 ≤ pc → reg ctx .rdi = reg ctx .rbx) ∧ (pc = 0x4005ab → reg ctx .rsi = reg ctx .r14)
  else if pc ≤ 0x4005bf then
    let r := if pc ≤ 0x4005b6 then rax else rcx
    reg ctx .r14 = reg ctx .rsp + 7 ∧
    (r = eintr → HeartbeatAt .sent h s fd) ∧
    (r = 1 → ∃ b, echoed b ∧ Control.gateByte s (reg ctx .r14) = some b ∧ BssByte (reg ctx .r14)) ∧
    (pc = 0x4005b4 → Branch ctx 4 (rax = eintr)) ∧ (pc = 0x4005bf → Branch ctx 5 (rcx ≠ 1)) ∧
    (0x4005bb ≤ pc → rax.toNat % 256 = 1)
  else if pc ≤ 0x4005c6 then
    rax.toNat % 256 = 1 ∧ ∃ b, echoed b ∧ Control.gateByte s (reg ctx .rsp + 7) = some b ∧
      BssByte (reg ctx .rsp + 7) ∧
      (pc = 0x4005c6 → Branch ctx 5 (b ≠ 0xb7))
  else if pc ≤ 0x4005cb then echoed 0xb7 ∧ (pc = 0x4005cb → reg ctx .rdi = reg ctx .rbx)
  else if pc = 0x4005d0 then rax.msb = false → Stage.closed.Holds h
  else if pc = 0x4005dc then True
  else if pc ≤ 0x4005e5 then rax.toNat % 256 = 0 → Stage.closed.Holds h
  else False

/-- Rows of the raw syscall wrappers, by the call chain that entered them. Before the `SYSCALL`
the row holds the caller's facts and the call's arguments (and its number at the `SYSCALL`); at
the wrapper's `ret` it holds the caller's post-call facts. In call mode a `write` or `connect`
may already have emitted. -/
def wrapperRow (chain : List Nat) (mode : Mode) (h : List Edge) (s : KernelState)
    (ctx : ThreadContext) : Prop :=
  let pc := ctx.RIP.toNat
  let rax := ctx.get .rax
  let nr := fun (sys : Nat) (n : Nat) => pc = sys → reg ctx .rax = n
  match chain with
  -- marker open (0x400370), reads and close; the paging probe
  | [0x400990, 0x40000a] =>
      0x400370 ≤ pc ∧ pc ≤ 0x400388 ∧ Stage.fresh.Holds h ∧ MarkerOnly s ∧ nr 0x400386 2 ∧
      mode.blocked? = false
  | [0x4009e9, 0x40000a] | [0x400a4b, 0x40000a] =>
      0x4000c0 ≤ pc ∧ pc ≤ 0x4000d0 ∧ Stage.fresh.Holds h ∧ MarkerOnly s ∧ nr 0x4000ce 0 ∧
      mode.blocked? = false
  | [0x400a6c, 0x40000a] =>
      0x400220 ≤ pc ∧ pc ≤ 0x400234 ∧ Stage.fresh.Holds h ∧ MarkerOnly s ∧ nr 0x400232 3 ∧
      mode.blocked? = false
  | [0x400a7a, 0x40000a] =>
      0x4002e0 ≤ pc ∧ pc ≤ 0x400308 ∧ Stage.fresh.Holds h ∧ MarkerOnly s ∧ nr 0x400306 9 ∧
      mode.blocked? = false
  -- NSM open (0x400390)
  | [0x400a88, 0x40000a] => 0x400390 ≤ pc ∧ pc ≤ 0x4003a8 ∧ Stage.fresh.Holds h ∧ nr 0x4003a6 2 ∧
      mode.blocked? = false
  -- `boot::connect`: socket (0x4001c0)
  | [0x400518, c, 0x40000a] =>
      let second := c == 0x400ac9
      let port := if second then 5000 else 9000
      (c = 0x400aa7 ∨ c = 0x400ac9) ∧ 0x4001c0 ≤ pc ∧ pc ≤ 0x4001dc ∧ reg32 ctx .rbp = port ∧
      (pc ≤ 0x4001da → (if second then Stage.closed else Stage.fresh).Holds h ∧
        (0x4001c5 ≤ pc → reg32 ctx .rdi = 0x28 ∧ reg ctx .rdi = 0x28) ∧
        (0x4001ca ≤ pc → reg ctx .rsi = 0x80001) ∧ (0x4001cc ≤ pc → reg ctx .rdx = 0) ∧
        nr 0x4001da 0x29) ∧
      (pc = 0x4001dc → rax.msb = false →
        ∃ id, (if second then Stage.session id else Stage.created id).Holds h ∧ SockFd s rax.toNat id ∧ FreshSocket s.external id)
  -- `boot::connect`: connect (0x4001e0)
  | [0x400542, c, 0x40000a] =>
      let second := c == 0x400ac9
      let port := if second then 5000 else 9000
      (c = 0x400aa7 ∨ c = 0x400ac9) ∧ 0x4001e0 ≤ pc ∧ pc ≤ 0x4001f5 ∧ reg32 ctx .rbp = port ∧
      ∃ id, SockFd s (reg ctx .rbx) id ∧
      (pc ≤ 0x4001f3 → reg ctx .rdi = reg ctx .rbx ∧
        (mode.blocked? = false → SockaddrPart s (reg ctx .rsi) port 16) ∧
        (0x4001e5 ≤ pc → reg ctx .rdx = 16) ∧ nr 0x4001f3 0x2a ∧
        (((if second then Stage.session id else Stage.created id).Holds h ∧
          mode.blocked? = false ∧ FreshSocket s.external id) ∨
          (mode.blocked? = true ∧ (if second then Stage.sessionConnected id else Stage.connected id).Holds h ∧
            (second = false → TargetFd s (reg ctx .rdi)) ∧
            (second = true → PeerFd s (reg ctx .rdi) 5000)))) ∧
      (pc = 0x4001f5 → rax.msb = false →
        (if second then Stage.sessionConnected id else Stage.connected id).Holds h ∧
          ConnectPeer second s (reg ctx .rbx))
  -- `boot::heartbeat`: write (0x400160), read (0x4000c0) and close (0x400220)
  | [0x40057f, 0x400ab7, 0x40000a] =>
      0x400160 ≤ pc ∧ pc ≤ 0x400170 ∧
      (pc ≤ 0x40016e → reg ctx .rdi = reg ctx .rbx ∧ reg ctx .rsi = 0x40714e ∧ reg ctx .rdx = 1 ∧
        nr 0x40016e 1 ∧
        HeartbeatAt .connected h s (reg ctx .rbx)) ∧
      (pc = 0x400170 → (rax = eintr → HeartbeatAt .connected h s (reg ctx .rbx)) ∧
        (rax = 1 → HeartbeatAt .sent h s (reg ctx .rbx)))
  | [0x4005ab, 0x400ab7, 0x40000a] =>
      0x4000c0 ≤ pc ∧ pc ≤ 0x4000d0 ∧ reg ctx .r14 = reg ctx .rsp + 15 ∧
      (pc ≤ 0x4000ce → reg ctx .rdi = reg ctx .rbx ∧ reg ctx .rsi = reg ctx .r14 ∧ reg ctx .rdx = 1 ∧
        nr 0x4000ce 0 ∧ HeartbeatAt .sent h s (reg ctx .rbx)) ∧
      (pc = 0x4000d0 → (rax = eintr → HeartbeatAt .sent h s (reg ctx .rbx)) ∧
        (rax = 1 → ∃ b, HeartbeatAt (fun id => .echoed id b) h s (reg ctx .rbx) ∧
          Control.gateByte s (reg ctx .r14) = some b ∧ BssByte (reg ctx .r14)))
  | [0x4005cb, 0x400ab7, 0x40000a] =>
      0x400220 ≤ pc ∧ pc ≤ 0x400234 ∧
      (pc ≤ 0x400232 → reg ctx .rdi = reg ctx .rbx ∧ nr 0x400232 3 ∧
        HeartbeatAt (fun id => .echoed id 0xb7) h s (reg ctx .rbx)) ∧
      (pc = 0x400234 → rax.msb = false → Stage.closed.Holds h)
  | _ => False

/-- The boot row at a position: dispatch on the call chain. The wrappers are the raw syscall
wrappers `0x4000c0` (read), `0x400160` (write), `0x4001c0` (socket), `0x4001e0` (connect),
`0x400220` (close), `0x4002e0` (mmap) and the two `open_once` instances `0x400370`/`0x400390`. -/
noncomputable def bootRow (h : List Edge) (s : KernelState) (mode : Mode) (ctx : ThreadContext) :
    Prop :=
  match callers h with
  | [] => entryRow h s ctx
  | [0x40000a] => mainRow h s ctx
  | [0x400aa7, 0x40000a] => connectRow false h s ctx
  | [0x400ac9, 0x40000a] => connectRow true h s ctx
  | [0x400ab7, 0x40000a] => heartbeatRow h s ctx
  | chain => wrapperRow chain mode h s ctx

/-- Every position PID 1 occupies satisfies `row`, as in `Pid1Table`. -/
def Pid1Positions (row : Mode → ThreadContext → Prop) (s : KernelState) : Prop :=
  (Control.selected s → row .running (ThreadContext.capture s)) ∧
  ∀ task, s.external.task? pid1 = some task →
    (∀ ctx, task.phase = .parked ctx → row .running ctx) ∧
    (∀ entry, task.phase = .syscall entry → row (.inCall false) (Pid1Prov.savedIssueContext entry)) ∧
    (∀ entry wait, task.phase = .blocked entry wait →
      row (.inCall true) (Pid1Prov.savedIssueContext entry)) ∧
    (∀ entry code, task.phase = .interrupted entry code →
      row (.inCall true) (Pid1Prov.savedIssueContext entry))

/-- The ledger's content inside the boot prefix. -/
structure BootState (h : List Edge) (s : KernelState) : Prop where
  only : LinuxUserProofs.VM.OnlyTask s pid1
  phase : (monAt installed h).session.phase = .attest
  rows : Pid1Positions (bootRow h s) s
  /-- The session stream is empty throughout the boot prefix (the first framed read is past it). -/
  session : rawAt installed h = ByteArray.empty
  pending : (monAt installed h).session.pending = .empty
  ingress : Control.selected s → s.RIP.toNat = 0x400b56 →
    (monAt installed h).session.pending = .empty ∧ ∃ ch : SessionFd,
      (Stage.sessionConnected ch.socket).Holds h ∧ ch.live installed s ∧
      ((s.regValue .r15).setWidth 32).toNat = ch.fd

/-- **The boot ledger.** Vacuous once the trace has left the boot prefix. -/
def BootLedger (h : List Edge) (s : KernelState) : Prop :=
  siteAt h s = .boot → BootState h s

/-- The call chains inside the raw syscall wrappers before the first socket (marker `open`,
marker `read` and EOF `read`, `close`, the paging `mmap` probe, the NSM `open`). -/
def markerChains : List (List Nat) :=
  [[0x400990, 0x40000a], [0x4009e9, 0x40000a], [0x400a4b, 0x40000a], [0x400a6c, 0x40000a],
   [0x400a7a, 0x40000a], [0x400a88, 0x40000a]]

/-- The call chains inside the raw syscall wrappers of the socket protocol (`socket` and
`connect` from each `boot::connect`, and `write`, `read`, `close` from `boot::heartbeat`). -/
def socketChains : List (List Nat) :=
  [[0x400518, 0x400aa7, 0x40000a], [0x400518, 0x400ac9, 0x40000a],
   [0x400542, 0x400aa7, 0x40000a], [0x400542, 0x400ac9, 0x40000a],
   [0x40057f, 0x400ab7, 0x40000a], [0x4005ab, 0x400ab7, 0x40000a], [0x4005cb, 0x400ab7, 0x40000a]]

theorem wrapperRow_chain {chain mode h s ctx} (row : wrapperRow chain mode h s ctx) :
    chain ∈ markerChains ∨ chain ∈ socketChains := by
  unfold wrapperRow at row
  split at row <;> simp_all [markerChains, socketChains]

/-- Every boot row names one of the known call chains. -/
theorem bootRow_chain {h s mode ctx} (row : bootRow h s mode ctx) :
    callers h = [] ∨ callers h = [0x40000a] ∨
      (callers h = [0x400aa7, 0x40000a] ∨ callers h = [0x400ac9, 0x40000a] ∨
        callers h = [0x400ab7, 0x40000a]) ∨
      callers h ∈ markerChains ∨ callers h ∈ socketChains := by
  unfold bootRow at row
  split at row
  · exact .inl ‹_›
  · exact .inr (.inl ‹_›)
  · exact .inr (.inr (.inl (.inl ‹_›)))
  · exact .inr (.inr (.inl (.inr (.inl ‹_›))))
  · exact .inr (.inr (.inl (.inr (.inr ‹_›))))
  · exact .inr (.inr (.inr (wrapperRow_chain row)))

/-- While PID 1 is selected its phase is `.user`, so its only position is its live context. -/
theorem Pid1Positions.of_selected {row : Mode → ThreadContext → Prop} {u : KernelState}
    (sel : Control.selected u) (here : row .running (ThreadContext.capture u)) :
    Pid1Positions row u := by
  refine ⟨fun _ => here, fun task found => ?_⟩
  have user := Sub.Pid1Stack.phase_user (by simpa [found] using sel.2)
  refine ⟨fun ctx ph => ?_, fun entry ph => ?_, fun entry wait ph => ?_, fun entry code ph => ?_⟩ <;>
    (rw [user] at ph; cases ph)

end ProvableZdr.Gate.Proof.Boot
