import ProvableZdr.Gate.Proof.Sub.Port.BootEmission.Observation
import ProvableZdr.Gate.Proof.Sub.Port.BootEmission.SocketQuiet
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.CallConnect
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.CallClose
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.CallRead
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.CallWrite

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude

private theorem pending_args {s u : KernelState} {answers es c}
    {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (who : c.tid = pid1) :
    c.nr = (Engine.syscallNumber call.entry.context).toNat ∧ c.args = Engine.syscallArguments call.entry.context := by
  have source := Contracts.Attempt.call_reply rfl seen
  rw [who] at source
  obtain ⟨other, atOther, nr, args, _⟩ := source
  obtain rfl := Option.some.inj (atOther.symm.trans pending)
  exact ⟨nr, args⟩

private theorem acquisition_observation {h s w answers u es c}
    {call : KernelData.PendingSyscall s.external pid1}
    (k : Carried h s w (.reply answers) u es call.task call.entry)
    (ch : callers h = [0x400518, 0x400aa7, 0x40000a] ∨ callers h = [0x400518, 0x400ac9, 0x40000a])
    (pending : s.external.pendingSyscall? pid1 = some call)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (who : c.tid = pid1) :
    BootCallObservation h ⟨s, .reply answers, u, es⟩ c := by
  obtain ⟨cur, _, phase⟩ := pendingSyscall_lookup call
  obtain ⟨other, callEq, _, nr, log, packet | ⟨out, sockets⟩⟩ :=
    socket_edge_facts k ch call cur pending rfl rfl phase
  · obtain rfl := Option.some.inj (seen.symm.trans callEq)
    exact .inr ⟨packet, log⟩
  · obtain rfl := Option.some.inj (seen.symm.trans callEq)
    have number : Engine.syscallNumber call.entry.context = 41 := by
      apply BitVec.eq_of_toNat_eq
      exact (pending_args pending seen who).1.symm.trans nr
    obtain ⟨_, result⟩ := K2c.socket_reply k.inv k.parts.machine call cur pending number k.step
    apply Or.inl
    apply socket_control_noEmission seen who (.inl nr) out log _ sockets k.st.phase
    rw [result.events]
    rfl

private theorem connection_observation {h s w answers u es c}
    {call : KernelData.PendingSyscall s.external pid1}
    (k : Carried h s w (.reply answers) u es call.task call.entry)
    (ch : callers h = [0x400542, 0x400aa7, 0x40000a] ∨ callers h = [0x400542, 0x400ac9, 0x40000a])
    (pending : s.external.pendingSyscall? pid1 = some call)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (who : c.tid = pid1) :
    BootCallObservation h ⟨s, .reply answers, u, es⟩ c := by
  obtain ⟨cur, _, phase⟩ := pendingSyscall_lookup call
  obtain ⟨other, callEq, _, nr, log, packet | ⟨out, sockets⟩⟩ :=
    connect_edge_facts k ch call cur pending rfl rfl phase
  · obtain rfl := Option.some.inj (seen.symm.trans callEq)
    exact .inr ⟨packet, log⟩
  · obtain rfl := Option.some.inj (seen.symm.trans callEq)
    have number : Engine.syscallNumber call.entry.context = 42 := by
      apply BitVec.eq_of_toNat_eq
      exact (pending_args pending seen who).1.symm.trans nr
    obtain ⟨cm, id, _, _, _, row, pc, _, sock, _, _, _, _⟩ :=
      connect_setup k ch call cur pending rfl rfl phase
    dsimp only [connRow] at row
    obtain ⟨_, _, _, _, _, _, before, _⟩ := row
    have pre := before (by rw [pc]; decide)
    obtain ⟨rdi, readAddr, count, _, _⟩ := pre
    have port : (if (cm == 0x400ac9) = true then 5000 else 9000) = 9000 ∨
        (if (cm == 0x400ac9) = true then 5000 else 9000) = 5000 := by split <;> simp
    have argRdi : (call.entry.context.get .rdi).toNat = reg (Pid1Prov.savedIssueContext call.entry) .rbx := by
      exact rdi
    have argRdx : (call.entry.context.get .rdx).toNat = 16 := count (by rw [pc]; decide)
    have part := readAddr rfl
    have events := K2c.connect_reply_event_shapes k.parts.machine call cur pending number sock
      argRdi argRdx part port k.step
    apply Or.inl
    apply socket_control_noEmission seen who (.inr (.inl nr)) out log _ sockets k.st.phase
    rcases events with rfl | ⟨peer, rfl⟩ <;> rfl

private theorem send_reply_observation {h s w answers u es c}
    {call : KernelData.PendingSyscall s.external pid1}
    (k : Carried h s w (.reply answers) u es call.task call.entry)
    (ch : callers h = [0x40057f, 0x400ab7, 0x40000a])
    (pending : s.external.pendingSyscall? pid1 = some call)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (who : c.tid = pid1) :
    BootCallObservation h ⟨s, .reply answers, u, es⟩ c := by
  obtain ⟨cur, _, phase⟩ := pendingSyscall_lookup call
  obtain ⟨other, callEq, _, nr, log, packet | ⟨out, sockets⟩⟩ :=
    write_edge_facts k ch call cur pending rfl rfl phase
  · obtain rfl := Option.some.inj (seen.symm.trans callEq)
    exact .inr ⟨packet, log⟩
  · obtain rfl := Option.some.inj (seen.symm.trans callEq)
    obtain ⟨_, _, _, fd, _, _, _, _, _, _, _, live⟩ := K2d.write_setup k ch phase
    obtain ⟨f, id, opened, target, peer⟩ := live
    have file : (Edge.mk s (.reply answers) u es).callFile c = some f := by
      simp only [Edge.callFile, who, (pending_args pending seen who).2, fd]
      exact opened
    obtain ⟨_, _, _, _, result⟩ := K2d.write_replied k ch call cur pending rfl rfl phase
    have empty : es = [] := by
      cases result with
      | returned _ _ empty => exact empty
      | blocked _ _ empty => exact empty
      | sent events => rw [events] at out; cases out
    exact .inl (heartbeat_noEmission seen who (.inr nr) file target peer empty log sockets k.st.phase)

private theorem read_reply_observation {h s w answers u es c}
    {call : KernelData.PendingSyscall s.external pid1}
    (k : Carried h s w (.reply answers) u es call.task call.entry)
    (ch : callers h = [0x4005ab, 0x400ab7, 0x40000a])
    (pending : s.external.pendingSyscall? pid1 = some call)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (who : c.tid = pid1) :
    BootCallObservation h ⟨s, .reply answers, u, es⟩ c := by
  obtain ⟨cur, _, phase⟩ := pendingSyscall_lookup call
  obtain ⟨other, callEq, _, nr, log, packet | ⟨_, sockets⟩⟩ :=
    read_edge_facts k ch call cur pending rfl rfl phase
  · obtain rfl := Option.some.inj (seen.symm.trans callEq)
    exact .inr ⟨packet, log⟩
  · obtain rfl := Option.some.inj (seen.symm.trans callEq)
    obtain ⟨_, _, _, fd, _⟩ := K2d.read_setup k ch phase
    obtain ⟨id, f, _, _, _, opened, target, peer, result⟩ :=
      K2d.read_replied k ch call cur pending rfl rfl phase (read_live k ch phase)
    have file : (Edge.mk s (.reply answers) u es).callFile c = some f := by
      simp only [Edge.callFile, who, (pending_args pending seen who).2, fd]
      exact opened
    have empty : es = [] := by
      cases result with
      | returned _ _ empty => exact empty
      | blocked _ _ empty => exact empty
    exact .inl (heartbeat_noEmission seen who (.inl nr) file target peer empty log sockets k.st.phase)

private theorem close_reply_observation {h s w answers u es c}
    {call : KernelData.PendingSyscall s.external pid1}
    (k : Carried h s w (.reply answers) u es call.task call.entry)
    (ch : callers h = [0x4005cb, 0x400ab7, 0x40000a])
    (pending : s.external.pendingSyscall? pid1 = some call)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) :
    BootCallObservation h ⟨s, .reply answers, u, es⟩ c := by
  obtain ⟨cur, _, phase⟩ := pendingSyscall_lookup call
  obtain ⟨other, callEq, _, _, log, packet | ⟨out, _⟩⟩ :=
    close_edge_facts k ch call cur pending rfl rfl phase
  · obtain rfl := Option.some.inj (seen.symm.trans callEq)
    exact .inr ⟨packet, log⟩
  · obtain ⟨_, _, result⟩ := K2d.close_replied k ch call cur pending rfl rfl phase
      (close_live k ch phase) (close_sole k ch phase)
    rw [result.events] at out
    cases out

/-- Dispatch all socket-wrapper replies using their saved boot rows. -/
theorem socket_reply_observation : BootSocketReplyObservation := by
  intro h s w answers u es c call k chain pending seen who
  simp only [socketChains, List.mem_cons, List.not_mem_nil, or_false] at chain
  rcases chain with a1 | a2 | c1 | c2 | write | read | close
  · exact acquisition_observation k (.inl a1) pending seen who
  · exact acquisition_observation k (.inr a2) pending seen who
  · exact connection_observation k (.inl c1) pending seen who
  · exact connection_observation k (.inr c2) pending seen who
  · exact send_reply_observation k write pending seen who
  · exact read_reply_observation k read pending seen who
  · exact close_reply_observation k close pending seen

end ProvableZdr.Gate.Proof.Boot
