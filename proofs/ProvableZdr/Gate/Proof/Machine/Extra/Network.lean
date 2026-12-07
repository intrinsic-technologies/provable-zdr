import ProvableZdr.Gate.Proof.Machine.Extra.Connect
import ProvableZdr.Gate.Proof.Machine.Extra.Issue
import ProvableZdr.Gate.Proof.Machine.Extra.CopyRanges
import ProvableZdr.Gate.Proof.NetworkPeer
import ProvableZdr.Gate.LinuxLemmas.Fvpl

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs.EngineProjection

/-- Follow one live socket through a network event. Only the addressed socket changes, by the
event's effect. -/
private theorem network_socket {P : Socket → Prop}
    (effect : ∀ sock, P sock → ∀ event : Socket.NetworkEvent, P (event.effect sock))
    {k : KernelData} {id source} (hit : k.socket? id = some source) (ok : P source)
    (sid : SocketId) (ev : Socket.NetworkEvent) :
    ∃ after, (networkResult k sid ev).socket? id = some after ∧ P after := by
  rw [LinuxLemmas.Fvpl.networkResult_eq, LinuxLemmas.Fvpl.networkUpdate_socket]
  by_cases same : sid = id
  · exact ⟨ev.effect source, by simp [same, hit], effect _ ok ev⟩
  · exact ⟨source, by simp [same, hit], ok⟩

/-- Non-epoll descriptions keep their exact row. The source field excludes epoll
descriptions, so the framed observer determines every open-file lookup. -/
private theorem file_rows {h s u id event es} (stop : KernelStop h s)
    (step : Engine.step P s (.network id event) = .next u es) (fd : OpenFileId) :
    u.external.openFiles.openFiles.get? fd = s.external.openFiles.openFiles.get? fd := by
  let mask := fun (f : OpenFile) => match f.target.testEpoll with
    | .is _ => {f with target := .epoll {}} | .isNot | .unknown => f
  have seen := congrArg (fun v : EngineSocketView => v.file fd) (network_view step)
  change (u.external.openFiles.openFiles.get? fd).map mask = (s.external.openFiles.openFiles.get? fd).map mask at seen
  cases old : s.external.openFiles.openFiles.get? fd with
  | none =>
    cases later : u.external.openFiles.openFiles.get? fd <;> simp_all
  | some f =>
    have plain := stop.files fd f old
    have keep : mask f = f := by
      cases kind : f.target <;> simp [mask, kind, OpenTarget.testEpoll] <;> simp [kind] at plain
    rw [old, Option.map_some, keep] at seen
    obtain ⟨g, hit, eq⟩ := Option.map_eq_some_iff.mp seen
    rw [hit]
    congr 1
    cases kind : g.target <;> simp [mask, kind, OpenTarget.testEpoll] at eq <;> try exact eq
    subst f
    simp at plain

/-- A failed connection holds `ECONNRESET` (`socketErrors`, per socket). -/
private def errorsSafe (s : Socket) : Prop :=
  ∀ peer e, s.vsockState? = some (.failed peer e) → e = .ECONNRESET

/-- A network event fails a connection only with `ECONNRESET` (`LinuxLemmas.Fvpl.VsockMove.refused`). -/
private theorem effect_errors {sock : Socket} (before : errorsSafe sock)
    (ev : Socket.NetworkEvent) : errorsSafe (ev.effect sock) := by
  obtain ⟨state, proto⟩ := LinuxLemmas.Fvpl.vsock sock
  obtain ⟨st', eq, move⟩ := LinuxLemmas.Fvpl.effect_move proto ev
  intro peer e failed
  rw [eq] at failed
  cases move with
  | stay => exact before peer e (by simpa [Socket.vsockState?, proto] using failed)
  | refused p => simp_all [Socket.vsockState?]
  | established | stream => simp [Socket.vsockState?] at failed

private theorem socket_keys {k : KernelData} (id sid event) :
    ((networkResult k sid event).socket? id).isSome = (k.socket? id).isSome := by
  rw [LinuxLemmas.Fvpl.networkResult_eq, LinuxLemmas.Fvpl.networkUpdate_socket]
  split <;> simp

/-- Network inputs preserve the error classification on every socket that remains in the table. -/
theorem network_errors {h s u sid ev es} (stop : KernelStop h s) (_vs : OnlyVsockSockets s.external)
    (step : Engine.step P s (.network sid ev) = .next u es) : socketErrors u.external := by
  obtain ⟨addressed, row, enabled⟩ := network_enabled_of_step step
  obtain ⟨rfl, _⟩ := network_step row enabled step
  intro id sock hit
  have keys := socket_keys (k := s.external) id sid ev
  rw [show (networkResult s.external sid ev).socket? id = some sock from hit] at keys
  obtain ⟨old, was⟩ := Option.isSome_iff_exists.mp keys.symm
  obtain ⟨later, now, good⟩ := network_socket (P := errorsSafe)
    (fun _ ok ev => effect_errors ok ev) was (stop.sockets.2 id old was) sid ev
  cases Option.some.inj (now.symm.trans hit)
  exact good

private def retryState (connected : Bool) : Socket.VsockState → Bool
  | .connected .. => true
  | .connecting _ | .failed _ _ => !connected
  | _ => false

private def retrySocket (connected : Bool) (s : Socket) : Prop :=
  ∃ st, s.protocolState = .vsock st ∧ retryState connected st = true

private theorem effect_retry {connected sock} (ok : retrySocket connected sock) (event : Socket.NetworkEvent) :
    retrySocket connected (event.effect sock) := by
  obtain ⟨state, proto, prior⟩ := ok
  obtain ⟨st', eq, move⟩ := LinuxLemmas.Fvpl.effect_move proto event
  refine ⟨st', by rw [eq], ?_⟩
  cases move <;> simp_all [retryState]

private theorem lookup_wait {k : KernelData} {fd sock}
    (lookup : k.sockets.waitSocket? k.openFiles fd = some sock) :
    ∃ file id, k.openFiles.openFiles.get? fd = some file ∧ (!file.hasFlag Syscalls.Files.OpenFlags.O_PATH) = true ∧
      file.target = .socket id ∧ k.socket? id = some sock := by
  unfold SocketTable.waitSocket? at lookup
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at lookup
  obtain ⟨file, atFile, ok, path, rest⟩ := lookup
  have allowed : (!file.hasFlag Syscalls.Files.OpenFlags.O_PATH) = true := by
    unfold guard at path; split at path <;> first | assumption | contradiction
  split at rest <;> try contradiction
  rename_i id kind
  exact ⟨file, id, atFile, allowed, kind, rest⟩

/-- On lean-x86 every socket wait is a VSOCK wait. -/
theorem wait_vsock {k : KernelData} {w} (_only : OnlyVsockSockets k)
    (_ok : k.sockets.socketWaitValid k.openFiles k.nextPidIdentity w = true) : ∃ v, w = .vsock v := by
  cases w with
  | vsock v => exact ⟨v, rfl⟩

private theorem wait_retry {h s u sid ev es file connected} (stop : KernelStop h s)
    (step : Engine.step P s (.network sid ev) = .next u es) {sock}
    (found : s.external.sockets.waitSocket? s.external.openFiles file = some sock) (before : retrySocket connected sock) :
    ∃ later, u.external.sockets.waitSocket? u.external.openFiles file = some later ∧ retrySocket connected later := by
  obtain ⟨opened, id, fileRow, path, kind, socketRow⟩ := lookup_wait found
  have preserved := file_rows stop step file
  obtain ⟨addressed, row, enabled⟩ := network_enabled_of_step step
  obtain ⟨rfl, _⟩ := network_step row enabled step
  obtain ⟨after, atSocket, keeps⟩ := network_socket (P := retrySocket connected)
    (fun _ ok ev => effect_retry ok ev) socketRow before sid ev
  refine ⟨after, ?_, keeps⟩
  have fileAfter := preserved.trans fileRow
  change (networkResult s.external sid ev).openFiles.openFiles.get? file = some opened at fileAfter
  change (networkResult s.external sid ev).sockets.socket? id = some after at atSocket
  simp only [SocketTable.waitSocket?, fileAfter, Option.bind_eq_bind, Option.bind_some, path, kind]
  simp [guard, atSocket]

private theorem network_waits {h s u sid ev es} (stop : KernelStop h s) (native : OnlyVsockSockets s.external)
    (step : Engine.step P s (.network sid ev) = .next u es) : u.external.socketWaitsValid = true := by
  have tasks := (network_child_tables step).1
  have retry (fd connected) (test : Socket.VsockState → Bool) (matchesTest : ∀ st, test st = retryState connected st) :
      (s.external.sockets.waitSocket? s.external.openFiles fd).any (fun t => t.vsockState?.any test) = true →
      (u.external.sockets.waitSocket? u.external.openFiles fd).any (fun t => t.vsockState?.any test) = true := by
    rw [funext matchesTest]
    intro old
    cases before : s.external.sockets.waitSocket? s.external.openFiles fd with
    | none => simp [before] at old
    | some sock =>
      simp only [before, Option.any_some] at old
      cases protocol : sock.protocolState <;> simp [Socket.vsockState?, protocol] at old
      rename_i state
      obtain ⟨later, after, st, proto, ok⟩ := wait_retry stop step before ⟨state, protocol, old⟩
      simp [after, Socket.vsockState?, proto, ok]
  apply List.all_eq_true.mpr
  rintro ⟨id, task⟩ mem
  have was := List.all_eq_true.mp stop.sockets.1 (id,task) (tasks ▸ mem)
  cases held : task.heldWait with
  | none => simp [held]
  | some w =>
    cases w <;> simp only [held] at was ⊢ <;> try rfl
    case socket socket =>
      obtain ⟨v, rfl⟩ := wait_vsock native was
      cases v with
      | connect fd =>
        simp only [SocketTable.socketWaitValid] at was ⊢
        apply retry fd false _ _ was
        intro st; cases st <;> rfl
      | send it | receive it =>
        simp only [SocketTable.socketWaitValid, Bool.and_eq_true] at was ⊢
        refine ⟨was.1, retry it.file true _ ?_ was.2⟩
        intro st; cases st <;> rfl

/-- A network decision preserves all stop facts, including the error of every failed VSOCK
connection and the byte ranges of every blocked transfer. -/
theorem network_step {h s u sid ev es} (stop : KernelStop h s) (vs : OnlyVsockSockets s.external)
    (step : Engine.step P s (.network sid ev) = .next u es) :
    KernelStop (h ++ [⟨s, .network sid ev, u, es⟩]) u := by
  have project {α : Type} (f : KernelState → α) := congrArg f (congrArg EngineSocketView.machine (network_view step))
  have tasks (id) : u.external.task? id = s.external.task? id := project (fun v => v.external.task? id)
  have spaces (id) : u.external.space? id = s.external.space? id := project (fun v => v.external.space? id)
  have groups (id) : u.external.process? id = s.external.process? id := project (fun v => v.external.process? id)
  have pipes (id) : u.external.pipe? id = s.external.pipe? id := project (fun v => v.external.pipe? id)
  have fs : u.external.fileSystem = s.external.fileSystem := project (fun v => v.external.fileSystem)
  obtain ⟨addressed, row, enabled⟩ := network_enabled_of_step step
  have exactState := (LinuxUserProofs.EngineProjection.network_step row enabled step).1
  have socket (id) : (u.external.socket? id).isSome = (s.external.socket? id).isSome := by
    rw [exactState]
    exact socket_keys id sid ev
  have limit : u.external.sockets.nextSocket = s.external.sockets.nextSocket := by
    rw [exactState]
    rfl
  have bound : SocketIdsBelowNext u.external := by
    intro id sock hit
    have live : (s.external.socket? id).isSome = true := (socket id).symm.trans (by rw [hit]; rfl)
    obtain ⟨old,prior⟩ := Option.isSome_iff_exists.mp live
    exact limit ▸ stop.ownership.2 id old prior
  refine ⟨?_, ?_, ?_, ⟨network_waits stop vs step, network_errors stop vs step⟩, ?_, ?_, ?_, ?_,
    ⟨stop.ownership.1.of_rows stop.files (fun id _ hit => (file_rows stop step id).symm.trans hit),bound⟩⟩
  · intro id r resume
    have same : taskResume? u id = taskResume? s id := project (fun v => taskResume? v id)
    exact stop.debug id r (same.symm.trans resume)
  · intro id t e hit phase
    have before := (tasks id).symm.trans hit
    exact issued_next (stop.issue id t e before phase) _ ⟨_, before, phase⟩ ⟨_, hit, phase⟩
  · intro fd f hit
    have old := stop.files fd f ((file_rows stop step fd).symm.trans hit)
    cases kind : f.target <;> simp only [kind] at old <;> first | exact old | simpa only [pipes, socket] using old
  · intro id t w hit held fd ref
    obtain ⟨f, file, flags⟩ := stop.held _ _ _ ((tasks id).symm.trans hit) held fd ref
    exact ⟨_, (file_rows stop step fd).trans file, flags⟩
  · intro id t e w hit blocked scope
    have before := (tasks id).symm.trans hit
    have exe : childExecutable u id = childExecutable s id := by simp only [childExecutable, tasks, spaces]
    have prior := exe ▸ scope
    obtain ⟨args, _, child⟩ := stop.blocked _ _ _ _ before blocked prior
    exact ⟨waitArgs_of_space (spaces t.space) fs args, trivial, child⟩
  · intro id t p hit group
    exact stop.signals _ _ _ ((tasks id).symm.trans hit) ((groups t.process).symm.trans group)
  · intro id t hit
    exact stop.exitWork _ _ ((tasks id).symm.trans hit)

end ProvableZdr.Gate.Proof.Extra.KernelStop
