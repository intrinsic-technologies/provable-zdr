import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.HeartbeatReplies.WriteRetry
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.SocketConnect.ConnectReply
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.HeartbeatReplies.WriteCarried
import ProvableZdr.Gate.Proof.Machine.Extra.TransferSocketSource

namespace ProvableZdr.Gate.Proof.Boot.K2d
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Machine CallSetup
open ProvableZdr.Gate.Contracts.Wire

/-- The original one-byte scalar writer, together with the slot retaining its wait reference. -/
def HeartbeatSendWait (s : KernelState) (entry : SyscallEntry) (wait : Wait) : Prop :=
  ∃ it : SocketTransfer, wait = .socket (.vsock (.send it)) ∧
    descriptorId s pid1 (reg (Pid1Prov.savedIssueContext entry) .rbx) = some it.file ∧
    it.buffers = [⟨0x40714e,1⟩] ∧ it.remaining = 1 ∧ it.completed = 0

private theorem parked_kept {s u : KernelState} {task entry v sockets}
    (found : s.external.task? pid1 = some task) (same : SamePeers s.external.sockets sockets)
    (kernel : u.external = parkedWriter s.external task entry v sockets) :
    u.external.task? pid1 = some {task with phase := .parked (entry.complete v)} ∧ Kept s u := by
  have after : u.external.task? pid1 = some {task with phase := .parked (entry.complete v)} := by
    rw [kernel]; simp [parkedWriter,task?_setTask]
  refine ⟨after, fun t ne => ?_, by rw [kernel]; rfl,
    K2c.fds_eq found after rfl (by rw [kernel]; rfl) (by rw [kernel]; rfl), by rw [kernel]; exact same⟩
  rw [kernel]
  simp [parkedWriter,task?_setTask,Ne.symm ne]
  rfl

/-- Source registers determine the two rows at the heartbeat RET. -/
private theorem parked_write_rows {h : List Edge} {s u : KernelState} {answers es entry v} {task : Task}
    (pc : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x40016e)
    (ret : ∀ x, (entry.complete x).RIP.toNat = (Pid1Prov.savedIssueContext entry).RIP.toNat + 2)
    (found : u.external.task? pid1 = some {task with phase := .parked (entry.complete v)})
    (bad : v = eintr → HeartbeatAt .connected (h ++ [⟨s,.resume pid1 answers,u,es⟩]) u
      (reg (Pid1Prov.savedIssueContext entry) .rbx))
    (good : v = 1 → HeartbeatAt .sent (h ++ [⟨s,.resume pid1 answers,u,es⟩]) u
      (reg (Pid1Prov.savedIssueContext entry) .rbx)) :
    ∀ x, Control.scrubContext u = some (entry.complete x) →
      wrapperRow [0x40057f,0x400ab7,0x40000a] .running (h ++ [⟨s,.resume pid1 answers,u,es⟩])
        u (entry.complete x) := by
  intro x shown
  have visible := Sub.Pid1Stack.scrub_of_parked found (show (Task.Phase.parked (entry.complete v)) = _ from rfl)
  rw [visible] at shown
  rw [← Option.some.inj shown]
  have pcRet : (entry.complete v).RIP.toNat = 0x400170 := by rw [ret,pc]
  simp only [wrapperRow]
  refine ⟨by omega, by omega, fun p => absurd p (by omega), fun _ => ?_⟩
  simp only [write_rax,reg,Sub.Kept.complete_regs entry v .rbx (by decide)] at *
  exact ⟨bad,good⟩

/-- A resumed write either sends the heartbeat byte or leaves its socket history unchanged. -/
def WriteResumeObservation (h : List Edge) (e : Edge) : Prop :=
  ∃ c f id, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 1 ∧
    e.callFile c = some f ∧ f.target = .socket id ∧ installed.vsock.peer e.before f = some (3, 9000) ∧
    e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests ∧
    (SocketAction h e c ∨ (e.events = [] ∧ socketHistory installed (history (h ++ [e])) =
      socketHistory installed (history h)))

private theorem resume_write_walk {h s w answers u es task entry wait}
    (k : Carried h s w (.resume pid1 answers) u es task entry)
    (chain : callers h = [0x40057f,0x400ab7,0x40000a])
    (ph : task.phase = .blocked entry wait) (off : s.external.current ≠ some pid1)
    (origin : HeartbeatSendWait s entry wait) :
    CarriedOutcome (callers h) h s (.resume pid1 answers) u es entry ∧
      WriteResumeObservation h ⟨s, .resume pid1 answers, u, es⟩ := by
  obtain ⟨it,rfl,slot,buf,len,start⟩ := origin
  have c : callers h ∈ socketChains := by simp [chain,socketChains]
  have row := (saved_rows k.st c k.found).2 _ ph
  rw [chain] at row
  obtain ⟨lo,hi,pre,_⟩ := row
  obtain ⟨site,_,_,ret⟩ := saved_site k.parts.machine k.found k.carries
  have pcnr : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x40016e ∧
      (Engine.syscallNumber entry.context).toNat = 1 := by
    simp only [Coverage.syscallRows,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at site
    omega
  obtain ⟨rdi,rsi,rdx,rax,id,stage,sock,peer,liveSource⟩ := pre (by omega)
  obtain ⟨file,opened,target⟩ := sockFd_target sock
  obtain ⟨table,desc,tab,lookup,stored⟩ := descriptorFile_parts k.found opened
  have fileEq : desc.openFileId = it.file := by
    simpa only [descriptorId,k.found,tab,lookup,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq] using slot
  rw [fileEq] at stored
  have retained : DescriptorRetains s.external it.file := ⟨_,table,_,desc,tab,lookup,fileEq⟩
  have present := k.parts.stop.files _ _ stored
  rw [target] at present
  obtain ⟨socket,found⟩ := Option.isSome_iff_exists.mp present
  have address {remote q} (con : socket.protocolState = .vsock (.connected remote q)) :
      installed.vsock.peer s file = some (3,9000) := by
    have actual : installed.vsock.peer s file = some (remote.cid.toNat,remote.port.toNat) := by
      rw [vsock_peer_eq]
      simp [target,KernelData.socketForTarget?,found,LinuxUser.Socket.vsockState?,con]
    rw [actual,peer.1 file opened _ actual]
  have port : ∀ remote q, socket.protocolState = .vsock (.connected remote q) → remote.port = 9000 := by
    intro remote q con
    have eq := address con
    rw [vsock_peer_eq] at eq
    simp [target,KernelData.socketForTarget?,found,LinuxUser.Socket.vsockState?,con] at eq
    exact BitVec.eq_of_toNat_eq eq.2
  have sourcePeer : installed.vsock.peer s file = some (3, 9000) := by
    obtain ⟨_, openedFile, sid, openedSocket, remote, q, lookup, kind, known, conn, _⟩ :=
      k.parts.stop.transfer_socket_source true k.found ph
    have sameFile : openedFile = file := Option.some.inj (lookup.symm.trans stored)
    subst openedFile
    have sameId : sid = id := OpenTarget.socket.inj (kind.symm.trans target)
    subst sid
    have sameSocket : openedSocket = socket := Option.some.inj (known.symm.trans found)
    subst openedSocket
    exact address conn
  let raw := Engine.syscallArguments entry.context
  have fileOf (r : Option Int) : (Edge.mk s (.resume pid1 answers) u es).callFile
      ⟨pid1, 1, raw, r⟩ = some file := by
    simpa only [Edge.callFile, k.found, Task.heldWait, ph, Wait.references, SocketWait.references,
      List.head?_cons, bind, Option.bind] using stored
  have observed {r : Option Int} (call : (Edge.mk s (.resume pid1 answers) u es).call =
      some ⟨pid1, 1, raw, r⟩) (log : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests)
      (fact : SocketAction h ⟨s, .resume pid1 answers, u, es⟩ ⟨pid1, 1, raw, r⟩ ∨
        (es = [] ∧ socketHistory installed (history (h ++ [⟨s, .resume pid1 answers, u, es⟩])) =
          socketHistory installed (history h))) :
      WriteResumeObservation h ⟨s, .resume pid1 answers, u, es⟩ :=
    ⟨_, file, id, call, rfl, rfl, fileOf _, target, sourcePeer, log, fact⟩
  obtain ⟨r,run,_⟩ := Contracts.Attempt.resume_step_run k.step
  obtain ⟨state,events⟩ := accepted_resume_state run k.step
  have ext : u.external = r.kernel := congrArg (·.external) state
  have result := heartbeat_write_retry k.parts.machine k.inv.endpoint.refined.machine.images k.found ph off
    stored target found retained buf len start port run
  have onlyOf (kept : Kept s u) : VM.OnlyTask u pid1 := by
    intro t who got
    by_cases eq : t = pid1
    · exact eq
    · exact k.st.only t who ((kept.others t eq).symm.trans got)
  have callEq {v : BitVec 64} (after : u.external.task? pid1 = some {task with phase := .parked (entry.complete v)}) :
      (Edge.mk s (.resume pid1 answers) u es).call = some ⟨pid1,1,Engine.syscallArguments entry.context,some v.toInt⟩ := by
    simp [Edge.call,k.found,ph,after,pcnr.2,write_rax]
  rw [chain]
  cases result with
  | quiet v ne kernel ev =>
    obtain ⟨after,kept⟩ := parked_kept k.found (SamePeers.refl _) (ext.trans kernel)
    have call := callEq after
    have out : es.filterMap installed.vsock.output = [] := by rw [events,ev]; rfl
    obtain ⟨st', historyEq⟩ := quiet_stage (h := h) call (by simp) (.inl (by simp)) out stage
    refine ⟨⟨onlyOf kept,K2a.phase_step (write_phase call rfl rfl k.st.phase (attest_phase k.st.phase).1
      out kept.nsm) k.st.phase,K2a.raw_step out,parked_write_rows pcnr.1 ret after (fun _ =>
        ⟨id,st',sockFd_kept kept sock,peerFd_kept kept peer,livePeer_kept kept liveSource⟩) (fun one => (ne one).elim),?_,?_⟩,
      observed call kept.nsm (.inr ⟨events.trans ev, historyEq⟩)⟩
    · intro t ft phase; cases Option.some.inj (after.symm.trans ft); cases phase
    · intro t wt ft phase; cases Option.some.inj (after.symm.trans ft); cases phase
  | sent sockets same active remote q sockAt connected kernel ev =>
    cases Option.some.inj (sockAt.symm.trans found)
    obtain ⟨after,kept⟩ := parked_kept k.found same (ext.trans kernel)
    have call := callEq after
    have packet : es.filterMap installed.vsock.output = [.stream id (octets [0xb7])] := by rw [events,ev]; rfl
    have st' := sent_stage call rfl (by rfl) packet stage
    have callFile := fileOf (some (1 : BitVec 64).toInt)
    have sid : installed.vsock.socketId file = some id := by
      change (match file.target with | .socket i => some i | _ => none) = _; rw [target]
    have targetPeer := peer_of_same (fun i => (kept.peers i).symm) (address connected)
    have sentAt : HeartbeatAt .sent (h ++ [⟨s,.resume pid1 answers,u,es⟩]) u
        (reg (Pid1Prov.savedIssueContext entry) .rbx) := by
      refine ⟨id,st',sockFd_kept kept sock,?_⟩
      first
      | exact ⟨peerFd_kept kept peer,file,id,(kept.fds _).trans opened,target,targetPeer⟩
      | exact peerFd_kept kept peer
    have obs := heartbeat_monitor (m := installed) (monAt installed h) call rfl (.inr rfl) callFile target
      (address connected) sid k.st.phase (attest_phase k.st.phase).1 (attest_phase k.st.phase).2
      (nsm_silent kept.nsm) (.inr ⟨_,packet⟩)
    have raw : rawAt installed (h ++ [⟨s,.resume pid1 answers,u,es⟩]) = rawAt installed h := by
      show (channels _).session = (channels _).session
      rw [st'.2.1,stage.2.1]; rfl
    refine ⟨⟨onlyOf kept,K2a.phase_step (by rw [obs]) k.st.phase,raw,
      parked_write_rows pcnr.1 ret after (fun eq => False.elim ((by decide : (1 : BitVec 64) ≠ eintr) eq))
        (fun _ => sentAt),?_,?_⟩, ?_⟩
    · intro t ft phase; cases Option.some.inj (after.symm.trans ft); cases phase
    · intro t wt ft phase; cases Option.some.inj (after.symm.trans ft); cases phase
    · obtain ⟨hist, chan, _⟩ := stage
      refine observed call kept.nsm (.inl (.send id file rfl callFile target sourcePeer packet ?_ ?_ ?_ ?_ ?_ ?_))
      · show (channels (vsockOut installed.vsock (history h))).active.lookup id = some 9000
        rw [chan]
        simp [Stage.channels]
      · show (channels (vsockOut installed.vsock (history h))).heartbeat = .empty
        rw [chan]
        rfl
      · exact congrArg SocketHistory.creations hist
      · exact congrArg SocketHistory.connected hist
      · exact congrArg SocketHistory.live hist
      · exact congrArg SocketHistory.heartbeatWritten hist
  | blocked kernel ev =>
    have ext' := ext.trans kernel
    have after : u.external.task? pid1 = some task := by rw [ext']; simp [task?_setTask]
    have kept : Kept s u := ⟨fun t ne => by rw [ext']; simp [task?_setTask,Ne.symm ne],
      by rw [ext']; rfl, K2c.fds_eq k.found after rfl (by rw [ext']; rfl) (by rw [ext']; rfl),
      by rw [ext']; exact SamePeers.refl _⟩
    have call : (Edge.mk s (.resume pid1 answers) u es).call =
        some ⟨pid1,1,Engine.syscallArguments entry.context,none⟩ := by simp [Edge.call,k.found,ph,after,pcnr.2]
    have out : es.filterMap installed.vsock.output = [] := by rw [events,ev]; rfl
    obtain ⟨st', historyEq⟩ := quiet_stage (h := h) call (by simp) (.inl (by simp)) out stage
    refine ⟨⟨onlyOf kept,K2a.phase_step (write_phase call rfl rfl k.st.phase (attest_phase k.st.phase).1
      out kept.nsm) k.st.phase,K2a.raw_step out,?_,?_,?_⟩,
      observed call kept.nsm (.inr ⟨events.trans ev, historyEq⟩)⟩
    · intro v shown; rw [scrub_none_of_carries after (.inr (.inl ⟨_,ph⟩))] at shown; cases shown
    · intro t ft phase; cases Option.some.inj (after.symm.trans ft); rw [ph] at phase; cases phase
    · intro t wt ft phase
      simp only [wrapperRow]
      exact ⟨lo,hi,fun _ => ⟨rdi,rsi,rdx,rax, id,st',sockFd_kept kept sock,peerFd_kept kept peer,livePeer_kept kept liveSource⟩,
        fun impossible => False.elim ((by omega : (Pid1Prov.savedIssueContext entry).RIP.toNat ≠ 0x400170) impossible)⟩

theorem resume_write_of_wait {h s w answers u es task entry wait}
    (k : Carried h s w (.resume pid1 answers) u es task entry)
    (chain : callers h = [0x40057f,0x400ab7,0x40000a])
    (ph : task.phase = .blocked entry wait) (off : s.external.current ≠ some pid1)
    (origin : HeartbeatSendWait s entry wait) :
    CarriedOutcome (callers h) h s (.resume pid1 answers) u es entry :=
  (resume_write_walk k chain ph off origin).1

/-- The heartbeat write resume's quiet or send observation, using the same retry proof. -/
theorem write_resume_edge_facts {h s w answers u es task entry wait}
    (k : Carried h s w (.resume pid1 answers) u es task entry)
    (chain : callers h = [0x40057f,0x400ab7,0x40000a])
    (ph : task.phase = .blocked entry wait) (off : s.external.current ≠ some pid1)
    (origin : HeartbeatSendWait s entry wait) :
    WriteResumeObservation h ⟨s, .resume pid1 answers, u, es⟩ :=
  (resume_write_walk k chain ph off origin).2

end ProvableZdr.Gate.Proof.Boot.K2d
