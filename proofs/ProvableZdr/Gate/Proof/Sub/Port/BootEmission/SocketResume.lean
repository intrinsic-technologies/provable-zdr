import ProvableZdr.Gate.Proof.Sub.Port.BootEmission.Observation
import ProvableZdr.Gate.Proof.Sub.Port.BootEmission.SocketQuiet
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.CallConnect
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.HeartbeatReplies.ReadResume
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.CallWrite

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude

private theorem connect_resume_observation {h s w answers u es c task entry wait}
    (k : Carried h s w (.resume pid1 answers) u es task entry)
    (chain : callers h = [0x400542, 0x400aa7, 0x40000a] ∨ callers h = [0x400542, 0x400ac9, 0x40000a])
    (phase : task.phase = .blocked entry wait)
    (seen : (Edge.mk s (.resume pid1 answers) u es).call = some c) (who : c.tid = pid1) :
    BootCallObservation h ⟨s, .resume pid1 answers, u, es⟩ c := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl, call⟩ := resume_setup k chain phase
  have nr : c.nr = 42 := congrArg Call.nr (Option.some.inj (seen.symm.trans call))
  obtain ⟨rfl, finish⟩ := K2c.connect_resume_end k.parts.stop k.parts.machine k.found phase
    (resume_held k phase) k.step
  have log := (K2c.stepEnd_view k.found finish).1
  exact .inl (socket_control_noEmission seen who (.inr (.inl nr)) rfl log rfl
    (K2c.connect_history_quiet seen nr rfl) k.st.phase)

/-- A boot resume either retains the socket history, sends the heartbeat byte, or observes its echo. -/
theorem socket_resume_observation : BootSocketResumeObservation := by
  intro h s w answers u es c task entry wait k chain phase off seen who
  simp only [socketChains, List.mem_cons, List.not_mem_nil, or_false] at chain
  have connect (ch : callers h = [0x400542, 0x400aa7, 0x40000a] ∨
      callers h = [0x400542, 0x400ac9, 0x40000a]) :=
    connect_resume_observation k ch phase seen who
  rcases chain with c1 | c2 | c3 | c4 | write | read | close
  · exact (socket_not_blocked k (.inl c1) phase).elim
  · exact (socket_not_blocked k (.inr c2) phase).elim
  · exact connect (.inl c3)
  · exact connect (.inr c4)
  · have saved := k.heartbeat_send_wait write phase K2d.heartbeat_write_issued K2d.heartbeat_write_reblocked
    obtain ⟨other, file, id, call, pid, nr, opened, target, peer, log, packet | ⟨empty, sockets⟩⟩ :=
      K2d.write_resume_edge_facts k write phase off saved
    · obtain rfl := Option.some.inj (seen.symm.trans call)
      exact .inr ⟨packet, log⟩
    · obtain rfl := Option.some.inj (seen.symm.trans call)
      exact .inl (heartbeat_noEmission call pid (.inr nr) opened target peer empty log sockets k.st.phase)
  · obtain ⟨other, file, id, call, pid, nr, opened, target, peer, empty, log, packet | sockets⟩ :=
      K2d.read_resume_edge_facts k read phase off
    · obtain rfl := Option.some.inj (seen.symm.trans call)
      exact .inr ⟨packet, log⟩
    · obtain rfl := Option.some.inj (seen.symm.trans call)
      exact .inl (heartbeat_noEmission call pid (.inl nr) opened target peer empty log sockets k.st.phase)
  · exact (K2d.close_not_blocked k close phase).elim

end ProvableZdr.Gate.Proof.Boot
