import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdLive
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.LedgerCalls

/-! PID 1's open, socket and pipe2 allocate previously free slots. Only a successful
close can remove the descriptor saved at activation. -/

namespace ProvableZdr.Gate.Proof.KfSigkill.ConfigFd
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs ForkHistory Sub.Pid1OpenSites

private theorem ne_free {s : KernelState} {ch : SessionFd} (old : ch.live installed s)
    {fd : Nat} (free : Pid1SlotFree s fd) : ch.fd ≠ fd := by
  rintro rfl
  have desc := old.1
  simp only [descriptorId, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at desc
  obtain ⟨t, tr, ft, table, e, slot, _⟩ := desc
  have empty := free t ft tr table
  unfold FileTable.occupied at empty
  rw [slot] at empty
  simp at empty

/-- A reply to a descriptor syscall preserves the active session when the close
argument is distinct. Only the peer projection depends on the socket protocol. -/
theorem live_fdReply_with_file {h s w u answers es ch} (inv : Invariant installed h s w)
    (mi : MachineInv s) (noRes : Pid1NoReserved s)
    (step : Engine.step P s (.reply answers) = .next u es)
    {call : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some call)
    (listed : (Engine.syscallNumber call.entry.context).toNat ∈ [2, 3, 41, 293])
    (close : Engine.syscallNumber call.entry.context = 3 →
      ch.fd ≠ ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat)
    (peer : SessionFile u ch → PeerKept s u ch) (old : SessionFd.live ch installed s) : ch.live installed u := by
  obtain ⟨_, cur, _, _, _, _, r, ran, final⟩ := fdReply_run inv mi step pending listed
  have keep {S : Nat → Prop} (frame : Pid1FdsEqExcept S s.external r.kernel)
      (outside : ¬ S ch.fd) := live_of_frame_with_file (frame.trans_fdsEq final) outside peer old
  have all (frame : Pid1FdsEq s.external r.kernel) :=
    keep (S := fun _ => False) (.of_fdsEq frame) id
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with number | number | number | number
  · have nr : Engine.syscallNumber call.entry.context = 2 := BitVec.eq_of_toNat_eq number
    rw [nr] at ran
    obtain ⟨_, _, _, fail | ⟨fd, _, _, fresh, _, frame⟩⟩ :=
      pid1_open_execute cur inv.endpoint.noKvm noRes ran
    · exact all fail.2.2
    · exact keep frame (ne_free old (fun t ft ht hft => (fresh t ft ht hft).1))
  · have nr : Engine.syscallNumber call.entry.context = 3 := BitVec.eq_of_toNat_eq number
    rw [nr] at ran
    obtain ⟨_, _, _, _, _, ⟨_, frame, _⟩ | ⟨_, _, frame, _⟩⟩ :=
      pid1_close_execute cur inv.endpoint.noKvm mi.sockets noRes ran
    · exact all frame
    · exact keep frame (close nr)
  · have nr : Engine.syscallNumber call.entry.context = 41 := BitVec.eq_of_toNat_eq number
    rw [nr] at ran
    obtain ⟨_, _, _, _, fail | ⟨fd, _, _, _, fresh, _, frame⟩⟩ :=
      pid1_socket_execute cur inv.endpoint.noKvm noRes ran
    · exact all fail.2.2
    · exact keep frame (ne_free old (fun t ft ht hft => (fresh t ft ht hft).1))
  · have nr : Engine.syscallNumber call.entry.context = 293 := BitVec.eq_of_toNat_eq number
    rw [nr] at ran
    obtain ⟨_, _, _, fail | ⟨_, rd, wr, _, fresh, _, _, _, frame⟩⟩ :=
      pid1_pipe2_fds cur inv.endpoint.noKvm noRes ran
    · exact all fail.2
    · exact keep frame (fun eq => eq.elim
        (ne_free old (fun t ft ht hft => (fresh t ft ht hft).1))
        (ne_free old (fun t ft ht hft => (fresh t ft ht hft).2.2.1)))

end ProvableZdr.Gate.Proof.KfSigkill.ConfigFd
