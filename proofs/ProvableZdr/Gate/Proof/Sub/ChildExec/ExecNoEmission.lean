import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecImage
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecPipes
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.EmitAttempts
import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillReply
import ProvableZdr.Gate.Proof.Sub.KfSigkill.EvHandlers
import ProvableZdr.Gate.Proof.Sub.KfSigkill.GateLiveExport
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ResumeOthersProof
import ProvableZdr.Gate.Contracts.Launch.ExecReturn

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Sub.ExecIsolation Extra.ChildTrack

open scoped LinuxUserProofs.VM.FileTableOrder in
/-- A committed exec cannot emit a launch observation. Signal delivery keeps the handler's
exit-free events and releasing the old descriptor table can only remove a pipe queue. -/
theorem childEmitNoExec : Sub.ChildAssembly.ChildEmitNoExec := by
  intro h s u w d es tid inv mi gate act other step frame emit
  cases hit : executed ⟨s, d, u, es⟩ tid with
  | false => rfl
  | true =>
    obtain ⟨answers, decision⟩ := Quiet.executed_reply hit
    change d = .reply answers at decision
    subst d
    obtain ⟨ref, _, _, _, _⟩ := pending_at_exec mi hit
    obtain ⟨_, found, _⟩ := pendingSyscall_lookup ref
    obtain ⟨call, r, ip, sp, pending, nr, run, out, done_⟩ :=
      KernelFrame.executed_handler mi step hit found
    obtain ⟨current, found, _⟩ := pendingSyscall_lookup call
    obtain ⟨v, ⟨kPipes, kTables⟩, same, holds⟩ := exec_read mi call nr run out
      (S := fun k => k.pipes = s.external.pipes ∧ k.fileTables = s.external.fileTables)
      ⟨rfl, rfl⟩ (fun held _ _ => by unfold StackGrowth.grow; split <;> exact held)
    have quiet := KfSigkill.pending_quiet KfSigkill.pid1ResumeOthers inv call other
    -- lean-x86: the fresh task is `execClean (scheduleRefresh v.cleared)` with fields replaced;
    -- none of those steps touches `signalPending`.
    have calm : v.fresh.signalPending = false := by
      rw [holds.fresh]
      show v.task.signalPending = false
      exact same ▸ quiet
    have notify : v.fresh.rseqNotify = false := by rw [holds.fresh]; rfl
    obtain ⟨after, events⟩ := exec_return out holds.selected
      (by simp [holds.installed.1, calm]) (by simp [holds.installed.1, notify]) done_
    rw [Emitting, step] at emit
    apply False.elim ∘ emit
    apply child_noEmission inv.endpoint.monitor act other gate frame.isolated.1 frame.isolated.2
    · rw [events]
      exact KfSigkill.handlerExitFree call inv mi pending (by rw [nr]; decide) run
    · intro f id fd _
      unfold descriptorFile? at fd
      simp only [found, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at fd
      obtain ⟨tab, table, _⟩ := fd
      have mTables := holds.midTables.trans kTables
      obtain ⟨made, tables⟩ := holds.builtTables
      have freshRow : v.built.fileTable? v.fresh.fileTable = some made := by
        simp only [KernelData.fileTable?, tables, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert_self]
      have distinct : v.fresh.fileTable ≠ (Rseq.scheduleRefresh v.task).fileTable := by
        intro eq
        have eq' : v.fresh.fileTable = call.task.fileTable := same ▸ eq
        have below := Execs.table_below_fold v.mid call.task.fileTable tab
          (by simpa only [KernelData.fileTable?, mTables] using table)
        rw [← eq', holds.freshTable] at below
        omega
      have kept := release_pipes holds.free holds.sockets freshRow distinct holds.released
      have pipes : u.external.pipes = r.kernel.pipes := by rw [after]; rfl
      rcases kept.queues id with before | gone
      · rw [pipeBytes_same (s := s) (u := u) (pipe := id) (by rw [pipes, before, holds.builtPipes, holds.midPipes, kPipes])]
        exact Nat.le_refl _
      · rw [pipeBytes_gone (u := u) (pipe := id) (by rw [pipes]; exact gone)]
        exact Nat.zero_le _
    · intro c seen
      obtain ⟨who, number⟩ := KfSigkill.reply_call current pending seen
      have number : c.nr = 59 := number.trans (by rw [nr]; rfl)
      obtain ⟨i, q, active, row, child⟩ := active_child inv other found
      refine ⟨by omega, by omega, i, q, active, row, who ▸ child, ?_⟩
      intro write
      omega

end ProvableZdr.Gate.Proof.Sub.ChildExec
