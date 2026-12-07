import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunAgreement
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdReply
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! Lifetime of the boot session through the record loop, with the close argument and
socket protocol facts localized to syscall completions after the activation instruction. -/

namespace ProvableZdr.Gate.Proof.KfSigkill.ConfigFd
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup ForkHistory Sub.Pid1OpenSites
open Sub.Kept

/-- The serving session is identified by its descriptor, open description and socket at boot. -/
def Serving (ch : SessionFd) (h : List Edge) : Prop :=
  ∃ pre e tail, h = pre ++ e :: tail ∧ (∃ i, e.decision = .run i) ∧
    Control.selected e.before ∧ e.before.RIP = 0x400b56 ∧ ch.live installed e.before ∧
    (e.before.regValue .r15 |>.setWidth 32).toNat = ch.fd

theorem live_step_at_with_file
    {h s w ch d u es} (inv : Invariant installed h s w) (src : ReadSrc h s) (past : ReadPast h)
    (old : ch.live installed s) (step : Engine.step P s d = .next u es)
    (close : ∀ call : KernelData.PendingSyscall s.external pid1, s.external.pendingSyscall? pid1 = some call →
      Engine.syscallNumber call.entry.context = 3 →
      ch.fd ≠ ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat)
    (peer : ((∃ answers, d = .reply answers) ∨ ∃ tid answers, d = .resume tid answers) → SessionFile u ch → PeerKept s u ch) :
    ch.live installed u := by
  have earlier : ∀ e ∈ h, MachineInv e.before := by
    intro e member
    obtain ⟨pre, tail, cut⟩ := List.append_of_mem member
    exact (past cut).parts.machine
  have mi := src.parts.machine
  have simple (kind : (∃ answers, d = .reply answers) ∨ ∃ tid answers, d = .resume tid answers)
      (skip : fdReply ⟨s, d, u, es⟩ = none) : ch.live installed u :=
    live_of_frame_with_file (S := fun _ => False)
      (.of_fdsEq (KernelFrame.pid1Fds_frame_at inv mi (KernelFrame.AllEntriesBacked.of_prefix inv.reached inv earlier) step kind (noPid1FdCompletion_of_fdReply (e := ⟨s,d,u,es⟩) mi skip)))
      id (peer kind) old
  cases d with
  | run i => exact live_run src.parts old step
  | schedule tid => exact live_schedule mi old step
  | network id event => exact SessionFd.live_network old step
  | trigger id answers =>
    rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
    contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    obtain ⟨_, facts⟩ := mi.procs
    rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
    contradiction
  | resume tid a => exact simple (.inr ⟨_, _, rfl⟩) rfl
  | reply answers =>
    cases completed : fdReply ⟨s, .reply answers, u, es⟩ with
    | none => exact simple (.inl ⟨_, rfl⟩) completed
    | some c =>
      simp only [fdReply] at completed
      split at completed <;> try contradiction
      obtain ⟨call, pending, hit⟩ := Option.bind_eq_some_iff.mp completed
      split at hit <;> try contradiction
      rename_i listed
      have noRes := (Sub.Pid1Table.ledgerAgrees_of_history inv earlier).noReserved
      exact live_fdReply_with_file inv mi noRes step pending listed (close call pending)
        (peer (.inl ⟨_, rfl⟩)) old

private theorem files_after {h s w pre x tail} (inv : Invariant installed h s w)
    (src : ReadSrc h s) (past : ReadPast h) (cut : h = pre ++ x :: tail) :
    Extra.KernelStop.usableFiles x.after.external := by
  have path := (last_segment (cut ▸ inv.reached)).2
  cases tail with
  | nil => cases path; exact src.parts.stop.files
  | cons y ys =>
    have atY := (past (pre := pre ++ [x]) (x := y) (tail := ys) (by simp [cut])).parts.stop.files
    cases path
    exact atY

end ProvableZdr.Gate.Proof.KfSigkill.ConfigFd
