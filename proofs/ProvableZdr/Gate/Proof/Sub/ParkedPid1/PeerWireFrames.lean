import ProvableZdr.Gate.Proof.Sub.ParkedPid1.PeerWire
import ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedPages
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Resources
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SignalEvents
import ProvableZdr.Gate.Contracts.Cleanup.RetrySilence
import ProvableZdr.Gate.Proof.Sub.ReadParts.WireReadBytes
import ProvableZdr.Gate.Proof.Machine.KernelFrame.PeerReply
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ParentSlot
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.HiddenParentFrame

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1
open Spec Spec.Gate LinuxUser LinuxUserProofs

structure WireResources (s u : KernelState) : Prop where
  bytes : ∀ {a bs}, bytesAt s a bs → bytesAt u a bs
  live : ∀ ch : SessionFd, ch.live installed s → ch.live installed u

/-- A surviving open description may have a new offset or flags. The session observer
only reads its target and the remote address in the socket table. -/
def SessionPeerKept (s u : KernelState) : Prop :=
  ∀ ch : SessionFd, ch.live installed s → ∀ f : OpenFile, f.target = .socket ch.socket →
    installed.vsock.peer u f = some (3,5000)

private theorem target_of_id {f : OpenFile} {id : Nat} (hit : installed.vsock.socketId f = some id) :
    f.target = .socket id := by
  change (match f.target with | .socket i => some i | _ => none) = some id at hit
  cases row : f.target <;> simp_all

theorem live_of_fds {s u : KernelState} (fds : ForkHistory.Pid1FdsEq s.external u.external)
    (peer : SessionPeerKept s u) (ch : SessionFd) (live : ch.live installed s) : ch.live installed u := by
  have atPeer := peer ch live
  obtain ⟨desc,f,file,id,_⟩ := live
  have target := target_of_id id
  simp only [descriptorId, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at desc
  obtain ⟨t,task,tab,table,ent,slot,key⟩ := desc
  obtain ⟨t',task',same,_⟩ := fds.task _ task
  obtain ⟨tab',table',«slots»,_⟩ := fds.table _ _ task table
  obtain ⟨f',file',_,kept⟩ := fds.openForth _ _ _ _ _ task table slot (key.symm ▸ file)
  have plain : PlainTarget f.target := by simp [target,PlainTarget]
  have target' := (kept.eq plain).trans target
  refine ⟨by simp only [descriptorId,task',same,table',«slots»,slot,bind,Option.bind_some,pure, key],f',key ▸ file',?_,atPeer f' target'⟩
  change (match f'.target with | .socket i => some i | _ => none) = some ch.socket
  rw [target']

private theorem peer_of_sockets {s u : KernelState} (same : u.external.sockets = s.external.sockets) :
    SessionPeerKept s u := by
  intro ch live f target
  obtain ⟨_,old,_,sock,peer⟩ := live
  have tag := target_of_id sock
  let remote (k : KernelData) (file : OpenFile) := do
    let row ← k.socketForTarget? file.target
    let .connected p _ ← row.vsockState? | none
    return (p.cid.toNat,p.port.toNat)
  rw [LinuxLemmas.peer_eq] at peer ⊢
  change remote u.external f = some (3,5000)
  change remote s.external old = some (3,5000) at peer
  simpa only [remote,target,tag,KernelData.socketForTarget?,KernelData.socket?,same] using peer

theorem wireResources_schedule {s u : KernelState} {tid es} (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) : WireResources s u := by
  have frame := KernelFrame.schedule mi step
  have fds := (ForkHistory.Pid1FdsEq.TablesOpenEq.schedule
    (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) step).toPid1FdsEq
  obtain ⟨old,was,_⟩ := mi.pid1.pid1Process.task
  obtain ⟨next,now,_⟩ := fds.task old was
  obtain ⟨t,found,kept⟩ := frame.tasks.tasks pid1 next now
  have sockets := congrArg KernelData.sockets frame.stored.fields
  exact ⟨fun read => by simpa only [bytesAt,memory,now,found,Option.bind_eq_bind,Option.bind_some,kept.1,
      KernelData.space?,frame.stored.spaces,frame.stored.backing] using read,
    live_of_fds fds (peer_of_sockets sockets)⟩

theorem wireResources_network {s u : KernelState} {id event es}
    (step : Engine.step P s (.network id event) = .next u es) : WireResources s u := by
  have view := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step)
  exact ⟨fun {a bs} read => Eq.mp (congrArg (a₁ := (EngineProjection.engineSocketView u).machine)
      (a₂ := (EngineProjection.engineSocketView s).machine) (fun k : KernelState => bytesAt k a bs) view).symm read,
    fun _ live => SessionFd.live_network live step⟩

private theorem visible_reply_off {s u es ctx answers} (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) (shown : Control.scrubContext s = some ctx) :
    s.external.current ≠ some pid1 := by
  intro active
  cases KernelFrame.reply mi step with
  | syscall call =>
    obtain rfl := Option.some.inj (call.selected.symm.trans active)
    obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
    simp [Control.scrubContext,found,phase] at shown
  | exit _ current found phase =>
    obtain rfl := Option.some.inj (current.symm.trans active)
    simp [Control.scrubContext,found,phase] at shown
  | start current found phase =>
    obtain rfl := Option.some.inj (current.symm.trans active)
    simp [Control.scrubContext,found,phase] at shown

/-- The archived channel accepts output only from PID 1. A visible PID 1 cannot be
the actor of a reply or a resume, and scheduling has no output for any target. -/
theorem parked_archived_output {h s w e ctx} (archive : Invariant installed h s w) (mem : e ∈ h)
    (mi : MachineInv e.before) (step : Engine.step P e.before e.decision = .next e.after e.events)
    (shown : Control.scrubContext e.before = some ctx) (other : CryptoBridge.Other pid1 e.before e.decision) :
    e.events.filterMap installed.vsock.output = [] := by
  obtain ⟨a,d,b,es⟩ := e
  cases d with
  | schedule t => rw [show (Edge.mk a (.schedule t) b es).events = [] from Extra.EngineReplay.scheduleEvents mi step]; rfl
  | run i => exact Cleanup.archived_peer_no_output archive mem (other i rfl)
  | reply _ => exact Cleanup.archived_peer_no_output archive mem (visible_reply_off mi step shown)
  | resume tid answers =>
    apply Cleanup.archived_peer_no_output archive mem
    intro actor
    obtain rfl : tid = pid1 := Option.some.inj actor
    obtain ⟨_,_,_,_,_,_,_,found,blocked,_⟩ := (KernelFrame.resume mi step).trace
    simp [Control.scrubContext,found,blocked] at shown
  | _ => exact Cleanup.archived_peer_no_output archive mem (by simp [Edge.actor])

/-- A single peer edge while a saved user context is visible, including its selection. -/
def ParkedWireStepAt : Prop :=
  ∀ {h s w d u es ctx}, Invariant installed h s w → SourceFacts h s →
    Engine.step P s d = .next u es → Control.scrubContext s = some ctx →
    CryptoBridge.Other pid1 s d → (ParkedWith u ctx ∨ d = .schedule pid1) →
    WireResources s u


/-- On a child reply or retry, the peer address of a connected socket held by PID 1
survives the raw socket operations. The FD number and open description are handled
separately by the kernel's PID-1 descriptor frame. -/
def ParkedSessionPeer : Prop :=
  ∀ {h s w d u es ctx}, Invariant installed h s w → SourceFacts h s →
    ((∃ a, d = .reply a) ∨ (∃ t a, d = .resume t a)) →
    Engine.step P s d = .next u es → Control.scrubContext s = some ctx → ParkedWith u ctx →
    SessionPeerKept s u

private theorem run_sockets {k u} (edits : KernelFrame.RunEdits k u) : u.sockets = k.sockets := by
  induction edits with
  | generated frame => obtain ⟨_,eq | ⟨_,_,_,_,_,_,eq⟩⟩ := frame.changes <;> rw [eq] <;> rfl
  | repair repaired =>
    unfold Attempt.repairWrite? at repaired
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at repaired
    obtain ⟨_,_,_,_,_,_,_,_,_,copy,rfl⟩ := repaired
    unfold KernelData.copyFilePage at copy
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
    obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copy
    rfl
  | growth grew =>
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := growStack?_eq_some grew
    unfold StackGrowth.grow
    split <;> rfl
  | syscall => rfl
  | @groupExit k pid proc sig _ _ =>
    have same := congrArg KernelData.sockets
      (KernelFrame.Stored.groupExit k pid proc (.killed sig true) (k.threadsInOrder pid)).fields
    exact same
  | trans _ _ first last => exact last.trans first

private def ParkedHandlerBytes : Prop :=
  ∀ {h s w d u es ctx}, Invariant installed h s w → SourceFacts h s →
    ((∃ a, d = .reply a) ∨ (∃ t a, d = .resume t a)) →
    Engine.step P s d = .next u es → Control.scrubContext s = some ctx → ParkedWith u ctx →
    ∀ {a bs}, bytesAt s a bs → bytesAt u a bs

/-- A kernel descriptor step with the facts at its source, including archived prefixes. -/
def SourceFdFrame : Prop :=
  ∀ {h s w d u es}, Invariant installed h s w → SourceFacts h s →
    Engine.step P s d = .next u es →
    ((∃ a, d = .reply a) ∨ ∃ t a, d = .resume t a) →
    Pid1OpenSites.NoPid1FdCompletion d s → ForkHistory.Pid1FdsEq s.external u.external

private theorem rows_of_bytes (isolation : ∀ {h s w}, Invariant installed h s w → SourceFacts h s →
      KernelFrame.ParentIsolation s.external) (bytes : ParkedHandlerBytes)
    (fds : SourceFdFrame) (socket : ParkedSessionPeer) : ParkedWireStepAt := by
  intro h s w d u es ctx inv src step shown other held
  have mi := src.machine
  have kernel (which : (∃ a, d = .reply a) ∨ (∃ t a, d = .resume t a))
      (parked : ParkedWith u ctx) (skip : Pid1OpenSites.fdReply ⟨s,d,u,es⟩ = none) :
      WireResources s u := by
    exact ⟨fun old => bytes inv src which step shown parked old,
      live_of_fds (fds inv src step which (Pid1OpenSites.noPid1FdCompletion_of_fdReply (e := ⟨s,d,u,es⟩) mi skip)) (socket inv src which step shown parked)⟩
  cases d with
  | schedule _ => exact wireResources_schedule mi step
  | network _ _ => exact wireResources_network step
  | run i =>
    have away := fun (on : Control.selected s) => other i rfl on.1
    have pages := ParentGuardMemory.peerRun mi away (isolation inv src) step
    have selectors := BssStep.run_peer away mi.pid1.pid1Process mi.defaultActions step mi.peerPages.2
    exact ⟨fun old => by simpa only [bytesAt,pages.memory_eq inv mi selectors.pid1Space] using old,
      live_of_fds (ForkHistory.Pid1FdsEq.TablesOpenEq.run mi step).toPid1FdsEq
        (peer_of_sockets (run_sockets (KernelFrame.run_edits mi step)))⟩
  | reply answers =>
    exact kernel (.inl ⟨answers,rfl⟩) (held.resolve_right (by intro eq; cases eq))
      (by simp [Pid1OpenSites.fdReply,visible_reply_off mi step shown])
  | resume tid answers =>
    exact kernel (.inr ⟨tid,answers,rfl⟩) (held.resolve_right (by intro eq; cases eq)) rfl
  | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact (show False from KernelFrame.accepted mi step).elim

/-- Outside the measured BSS, only these native child syscall handlers still need
to preserve the readable source byte during the parent's parked interval. -/
def ParkedReplyReads : Prop :=
  ∀ {h s w ans u es ctx}, Invariant installed h s w → SourceFacts h s →
    Engine.step P s (.reply ans) = .next u es → Control.scrubContext s = some ctx → ParkedWith u ctx →
    ∀ {a b}, ¬ Pid1BssAddress a → Control.gateByte s a = some b →
      KernelFrame.HandlerReadOn [0,1,9,19,20,59,231] s ans a b

/-- The wire only carries successful buffer reads. A peer retry may change mapping
metadata while preserving each observed byte and the zero-length buffer. -/
theorem parkedWireStepAt_of_sourceReads (isolation : ∀ {h s w}, Invariant installed h s w → SourceFacts h s →
      KernelFrame.ParentIsolation s.external) (reply : ParkedReplyReads)
    (fds : SourceFdFrame) (socket : ParkedSessionPeer) : ParkedWireStepAt := by
  refine @rows_of_bytes @isolation ?_ @fds @socket
  intro h s w d u es ctx inv src which step shown parked a bs old
  let e : Edge := ⟨s,d,u,es⟩
  have mi := src.machine
  have pk := src.extra.prefixData mi
  have iso := isolation inv src
  have idle : CallSetup.parentInstruction e = none := by
    rcases which with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ <;> rfl
  have bss {addr} (inside : Pid1BssAddress addr) :=
    KernelFrame.peer_bss_byte (e := e) inv mi pk src.extra.noKvmDevice step shown idle inside
  obtain ⟨task,was,_⟩ := mi.pid1.pid1Process.task
  have anchor : ∃ j, (Control.gateByte u j).isSome = true := by
    refine ⟨0x408000,?_⟩
    change (Control.gateByte e.after 0x408000).isSome = true
    rw [bss (by decide)]
    exact inv.endpoint.refined.machine.images.gateBssReadable was (by decide) (by decide)
  apply ReadParts.bytesAt_keep old anchor
  intro j bound
  change Control.gateByte e.after _ = Control.gateByte s _
  by_cases inside : Pid1BssAddress (a+j)
  · exact bss inside
  obtain ⟨space,vm⟩ : ∃ sp, s.external.space? task.space = some sp := by
    cases vm : s.external.space? task.space with
    | none => simp [bytesAt,memory,was,vm] at old
    | some sp => exact ⟨sp,rfl⟩
  let i : Fin bs.data.toList.length := ⟨j,by simpa only [Array.length_toList,ByteArray.size_data] using bound⟩
  have read := Receive.observed_bytes_of_bytesAt was vm old i
  change Control.gateByte s (a+j) = some _ at read
  rw [read]
  rcases which with ⟨ans,rfl⟩ | ⟨tid,ans,rfl⟩
  · exact KernelFrame.peer_reply_readable inv mi pk step shown read (fun _ => iso.readonly _)
      (KernelFrame.HandlerRead.of_remaining inv mi read
        (KernelFrame.HandlerReadOn.of_io_mmap_exec_exit inv mi pk read (iso.readonly _)
          (reply inv src step shown parked inside read)))
  · exact KernelFrame.peer_resume_readable_byte inv mi pk step shown read (iso.readonly _)

end ProvableZdr.Gate.Proof.Sub.ParkedPid1
