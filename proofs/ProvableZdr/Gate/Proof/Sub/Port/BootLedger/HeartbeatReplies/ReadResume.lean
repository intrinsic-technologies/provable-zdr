import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.HeartbeatReplies.ReadCarried
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.HeartbeatReplies.ReadResumeFrame
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.HeartbeatReplies.ReadWait
import ProvableZdr.Gate.Proof.Machine.Extra.TransferSocketSource
import ProvableZdr.Gate.Contracts.Wire.ReadbackPages

namespace ProvableZdr.Gate.Proof.Boot.K2d
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Machine CallSetup
open Contracts.Wire

/-- A resumed read either records a heartbeat echo or keeps the socket trace. -/
def ReadResumeObservation (h : List Edge) (e : Edge) : Prop :=
  ∃ c f id, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 0 ∧
    e.callFile c = some f ∧ f.target = .socket id ∧ installed.vsock.peer e.before f = some (3, 9000) ∧
    e.events = [] ∧ e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests ∧
    (SocketAction h e c ∨ socketHistory installed (history (h ++ [e])) = socketHistory installed (history h))

private theorem read_resume_walk {h s w answers u es task entry wait}
    (k : Carried h s w (.resume pid1 answers) u es task entry)
    (chain : callers h = [0x4005ab, 0x400ab7, 0x40000a])
    (ph : task.phase = .blocked entry wait) (off : s.external.current ≠ some pid1) :
    CarriedOutcome (callers h) h s (.resume pid1 answers) u es entry ∧
      ReadResumeObservation h ⟨s, .resume pid1 answers, u, es⟩ := by
  obtain ⟨file, flags, rfl, slot⟩ := k.heartbeat_receive_wait chain ph
    heartbeat_read_issued heartbeat_read_reblocked
  let raw := Engine.syscallArguments entry.context
  let args := Syscalls.Files.Read.Arguments.decode raw
  let it := Syscalls.Socket.Stream.scalar file flags raw.arg2 1
  let fd := reg (Pid1Prov.savedIssueContext entry) .rbx
  have c : callers h ∈ socketChains := by simp [chain, socketChains]
  have row := (saved_rows k.st c k.found).2 _ ph
  rw [chain] at row
  obtain ⟨lo, hi, r14, pre, _⟩ := row
  obtain ⟨site, arguments, _, ret⟩ := saved_site k.parts.machine k.found k.carries
  have pcNr : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x4000ce ∧
      (Engine.syscallNumber entry.context).toNat = 0 := by
    simp only [Coverage.syscallRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at site
    omega
  obtain ⟨rdi, rsi, rdx, nrRow, id, stage, sock, peerRow⟩ := pre (by omega)
  have peer : PeerFd s fd := by first | exact peerRow | exact peerRow.1
  have len : raw.arg3 = 1 := by
    dsimp only [raw]
    rw [arguments]
    exact BitVec.eq_of_toNat_eq rdx
  have buf : raw.arg2.toNat = reg (Pid1Prov.savedIssueContext entry) .r14 := by
    dsimp only [raw]
    rw [arguments]
    exact rsi
  have pcRet (v : BitVec 64) : (entry.complete v).RIP.toNat = 0x4000d0 := by rw [ret v, pcNr.1]
  have keep (v : BitVec 64) (r : X86.Syntax.Reg) (hr : r ≠ .rax) :
      reg (entry.complete v) r = reg (Pid1Prov.savedIssueContext entry) r := by
    simp only [reg]
    rw [Sub.Kept.complete_regs entry v r hr]
  have fits : raw.arg2.toNat + 1 ≤ AddressSpace.userAddressLimit := by
    rw [buf, r14, ← keep 1 .rsp (by decide)]
    obtain ⟨lower, upper⟩ := rsp_bss k.parts.frames.2.1 k.found k.carries 1 (pcRet 1)
    have limit : AddressSpace.userAddressLimit = 140737488351232 := by decide
    rw [limit]
    omega
  have range : args.buffer.toNat + args.count.toNat ≤ AddressSpace.userAddressLimit := by
    change raw.arg2.toNat + raw.arg3.toNat ≤ _
    rw [len]
    exact fits
  have shape : it = Syscalls.Socket.Stream.scalar file flags args.buffer (min args.count.toNat Syscalls.Files.maxRwCount) := by
    change Syscalls.Socket.Stream.scalar file flags raw.arg2 1 =
      Syscalls.Socket.Stream.scalar file flags raw.arg2 (min raw.arg3.toNat Syscalls.Files.maxRwCount)
    rw [len]
    rfl
  obtain ⟨f, opened, target⟩ := sockFd_target sock
  obtain ⟨table, desc, tab, lookup, stored⟩ := descriptorFile_parts k.found opened
  have eqSlot : desc.openFileId = file := by
    simpa only [descriptorId, k.found, tab, lookup, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Option.some.injEq, fd] using slot
  rw [eqSlot] at stored
  have retained : DescriptorRetains s.external it.file := ⟨_, table, _, desc, tab, lookup, eqSlot⟩
  obtain ⟨_, old, liveId, socket, remote, queue, atFile, atTarget, atSock, connected, _⟩ :=
    k.parts.stop.transfer_socket_source false k.found ph
  have sameFile : old = f := Option.some.inj (atFile.symm.trans stored)
  subst old
  have sameId : liveId = id := OpenTarget.socket.inj (atTarget.symm.trans target)
  subst liveId
  have peerOk : installed.vsock.peer s f = some (3, 9000) := by
    have address : installed.vsock.peer s f = some (remote.cid.toNat, remote.port.toNat) := by
      rw [vsock_peer_eq]
      simp [target, KernelData.socketForTarget?, atSock, LinuxUser.Socket.vsockState?, connected]
    rw [address, peer.1 f opened _ address]
  have conn : Connected ⟨resumeKernel s.external task entry, answers, [], none, Engine.cpuInfo P⟩
      it id socket remote queue := ⟨⟨f, stored, target⟩, atSock, connected⟩
  obtain ⟨events, result, fds, pn, others⟩ := read_resume_frame k.parts.machine k.found ph off shape range retained conn k.step
  have kept : Kept s u := ⟨others, pn.2, fds, pn.1⟩
  have only : VM.OnlyTask u pid1 := by
    intro tid t found
    by_cases ne : tid = pid1
    · exact ne
    · exact k.st.only tid t ((kept.others tid ne).symm.trans found)
  have out : es.filterMap installed.vsock.output = [] := by rw [events]; rfl
  have sid : installed.vsock.socketId f = some id := by
    change (match f.target with | .socket sock => some sock | _ => none) = _
    rw [target]
  have fileOf (r : Option Int) : (Edge.mk s (.resume pid1 answers) u es).callFile
      ⟨pid1, 0, raw, r⟩ = some f := by
    simpa only [Edge.callFile, k.found, Task.heldWait, ph, Wait.references, SocketWait.references,
      List.head?_cons, bind, Option.bind] using
      (show s.external.openFiles.openFiles.get? it.file = some f from stored)
  have monitor {r : Option Int} (call : (Edge.mk s (.resume pid1 answers) u es).call =
      some ⟨pid1, 0, raw, r⟩) :
      (monAt installed (h ++ [⟨s, .resume pid1 answers, u, es⟩])).session.phase = .attest := by
    have obs := heartbeat_monitor (m := installed) (monAt installed h) call rfl (.inl rfl) (fileOf r)
      target peerOk sid k.st.phase (attest_phase k.st.phase).1 (attest_phase k.st.phase).2
      (nsm_silent kept.nsm) (.inl out)
    exact K2a.phase_step (by rw [obs]) k.st.phase
  have sk := sockFd_kept kept sock
  have pk := peerFd_kept kept peer
  have live := peer_of_same (fun i => (kept.peers i).symm) peerOk
  let next := h ++ [⟨s, .resume pid1 answers, u, es⟩]
  have sentAt (held : (Stage.sent id).Holds next) : HeartbeatAt .sent next u fd := by
    refine ⟨id, held, sk, ?_⟩
    first | exact pk | exact ⟨pk, f, id, (fds _).trans opened, target, live⟩
  have observed {r : Option Int} (call : (Edge.mk s (.resume pid1 answers) u es).call = some ⟨pid1, 0, raw, r⟩)
      (result : SocketAction h ⟨s, .resume pid1 answers, u, es⟩ ⟨pid1, 0, raw, r⟩ ∨
        socketHistory installed (history next) = socketHistory installed (history h)) :
      ReadResumeObservation h ⟨s, .resume pid1 answers, u, es⟩ :=
    ⟨_, f, id, call, rfl, rfl, fileOf r, target, peerOk, events, kept.nsm, result⟩
  have oneByte {t : Task} (found : u.external.task? pid1 = some t)
      (pages : ReadablePrefix u.external t.space raw.arg2.toNat 1) :
      ∃ b, returnedBytes ⟨s, .resume pid1 answers, u, es⟩ ⟨pid1, 0, raw, some 1⟩ raw.arg2 = some (octets [b]) ∧
        Control.gateByte u raw.arg2.toNat = some b := by
    obtain ⟨space, mapped, read⟩ := pages 0 (by decide)
    obtain ⟨bs, mem, _⟩ := memory_of_readable_pages (a := raw.arg2.toNat) (n := 1) found mapped (by
      intro i hi
      obtain rfl : i = 0 := by omega
      exact ⟨by unfold AddressSpace.isUserAddress; simp only [decide_eq_true_eq]; omega, read⟩)
    obtain ⟨b, rfl, gb⟩ := memory_one mem
    exact ⟨b, by simpa [returnedBytes, guard] using mem, gb⟩
  rw [chain]
  obtain ⟨t, found, blocked | ⟨v, parked, bound, pages⟩⟩ := result
  · have call : (Edge.mk s (.resume pid1 answers) u es).call = some ⟨pid1, 0, raw, none⟩ := by
      simp [Edge.call, k.found, ph, found, blocked, pcNr.2, raw]
    obtain ⟨held, historyEq⟩ := quiet_stage (h := h) call (by simp) (.inr (by simp)) out stage
    refine ⟨⟨only, monitor call, K2a.raw_step out, ?_, ?_, ?_⟩, observed call (.inr historyEq)⟩
    · intro value shown
      rw [scrub_none_of_carries found (.inr (.inl ⟨_, blocked⟩))] at shown
      cases shown
    · intro t' hit pending
      obtain rfl := Option.some.inj (found.symm.trans hit)
      rw [blocked] at pending
      cases pending
    · intro t' wait hit phase
      simp only [wrapperRow]
      exact ⟨lo, hi, r14, fun _ => ⟨rdi, rsi, rdx, nrRow, sentAt held⟩,
        fun impossible => False.elim (by omega)⟩
  · have call : (Edge.mk s (.resume pid1 answers) u es).call = some ⟨pid1, 0, raw, some v.toInt⟩ := by
      simp [Edge.call, k.found, ph, found, parked, pcNr.2, write_rax, raw]
    have visible := Sub.Pid1Stack.scrub_of_parked found parked
    refine ⟨⟨only, monitor call, K2a.raw_step out, ?_, ?_, ?_⟩, ?_⟩
    · intro value shown
      rw [visible] at shown
      rw [← Option.some.inj shown]
      simp only [wrapperRow]
      refine ⟨by rw [pcRet]; decide, by rw [pcRet]; decide, ?_, fun p => absurd p (by rw [pcRet]; decide),
        fun _ => ⟨fun intr => ?_, fun one => ?_⟩⟩
      · rw [keep _ .r14 (by decide), keep _ .rsp (by decide)]
        exact r14
      · rw [write_rax] at intr
        subst v
        rw [keep _ .rbx (by decide)]
        exact sentAt (quiet_stage (h := h) call (by simp) (.inr (by change decide (0 < eintr.toInt) = false; decide)) out stage).1
      · rw [write_rax] at one
        subst v
        obtain ⟨b, bytes, gb⟩ := oneByte found pages
        have echoed := echo_stage (b := b) call rfl rfl (by rw [fileOf]; exact sid) rfl out bytes stage
        refine ⟨b, ?_, ?_, ?_⟩
        · rw [keep _ .rbx (by decide)]
          refine ⟨id, echoed, sk, ?_⟩
          first | exact pk | exact ⟨pk, f, id, (fds _).trans opened, target, live⟩
        · rw [keep _ .r14 (by decide), ← buf]
          exact gb
        · rw [keep _ .r14 (by decide), r14, ← keep 1 .rsp (by decide)]
          exact rsp_bss k.parts.frames.2.1 k.found k.carries 1 (pcRet 1)
    · intro t' hit pending
      obtain rfl := Option.some.inj (found.symm.trans hit)
      rw [parked] at pending
      cases pending
    · intro t' wait hit blocked
      obtain rfl := Option.some.inj (found.symm.trans hit)
      rw [parked] at blocked
      cases blocked

    · by_cases pos : 0 < v.toInt
      · have small : v.toInt.toNat ≤ 1 := by
          change v.toInt.toNat ≤ raw.arg3.toNat at bound
          rwa [len] at bound
        have one := toInt_one pos small
        subst v
        obtain ⟨b, bytes, _⟩ := oneByte found pages
        obtain ⟨hist, _, _⟩ := stage
        refine observed call (.inl (.receive id f b rfl (fileOf _) target peerOk rfl out ?_ ?_ ?_ ?_ bytes))
        · exact congrArg SocketHistory.creations hist
        · exact congrArg SocketHistory.connected hist
        · exact congrArg SocketHistory.live hist
        · exact congrArg SocketHistory.heartbeatWritten hist
      · exact observed call (.inr (quiet_stage (h := h) call (by simp) (.inr (by simpa using pos)) out stage).2)

/-- A heartbeat receive retry leaves the saved read row, or the completed wrapper row
with the original stage on EINTR and the echoed byte on success. -/
theorem read_resume_outcome {h s w answers u es task entry wait}
    (k : Carried h s w (.resume pid1 answers) u es task entry)
    (chain : callers h = [0x4005ab, 0x400ab7, 0x40000a])
    (ph : task.phase = .blocked entry wait) (off : s.external.current ≠ some pid1) :
    CarriedOutcome (callers h) h s (.resume pid1 answers) u es entry := (read_resume_walk k chain ph off).1

/-- The heartbeat read resume's quiet or echo observation, using the same scalar read proof. -/
theorem read_resume_edge_facts {h s w answers u es task entry wait}
    (k : Carried h s w (.resume pid1 answers) u es task entry)
    (chain : callers h = [0x4005ab, 0x400ab7, 0x40000a])
    (ph : task.phase = .blocked entry wait) (off : s.external.current ≠ some pid1) :
    ReadResumeObservation h ⟨s, .resume pid1 answers, u, es⟩ :=
  (read_resume_walk k chain ph off).2

end ProvableZdr.Gate.Proof.Boot.K2d
