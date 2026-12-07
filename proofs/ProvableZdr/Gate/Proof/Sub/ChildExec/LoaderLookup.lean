import ProvableZdr.Gate.Proof.Sub.ChildExec.LoaderComplete
import ProvableZdr.Gate.Proof.Sub.ChildExec.LoaderPath

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.Loader
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Walk Execs Procs Procs.ExecCall KfSigkill KfSigkill.EvExec Sub.ExecIsolation
open Contracts.Reply.HandlerEvents

set_option maxHeartbeats 3200000 in
/-- Before choosing pending work, the handler copies and opens the measured pathname.
The returns keep the event list (`LinuxLemmas.Execve.Trace.execute_cases`). Every other run reaches
`Execve.complete` with pending work that carries the inode opened there
(`LinuxLemmas.Execve.Values.execute_values`). -/
theorem execute_files {h s w} (inv : Invariant installed h s w) {tid task entry child}
    (who : s.external.current = some tid) (row : s.external.task? tid = some task)
    (ph : task.phase = .syscall entry) (off : tid ≠ pid1) (state : HandlerState child s.external)
    (alone : ((s.external.threadsInOrder task.process).filter (fun x => x.1 != tid)).isEmpty = true)
    {raw : RawArguments} (pathAt : ∀ space alloc path, s.external.currentSpace? = some space →
      Files.copyPath space s.external.backing raw.arg1.toNat alloc = .copied path → path = enginePath)
    {ctx v last} (start : ctx.kernel = s.external) (ran : (Execve.execute raw).run ctx = .ok (v,last))
    (old : FilesAt 4 ctx.events) : FilesAt 4 last.events := by
  let fresh := s.external.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))
  have refreshed : fresh.task? tid = some (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) := by
    dsimp [fresh]; rw [task?_setTask,ite_eq_left rfl]
  have h1 : HandlerState child fresh :=
    state.setTask row _ (by
      change rowView (Rseq.scheduleRefresh task) = _
      obtain ⟨_,flag⟩ := row_rseq state.facts.tasks row
      unfold rowView Rseq.scheduleRefresh
      simp only [flag]; cases task.rseq <;> rfl) rfl rfl
  -- `complete` from the refreshed row never returns, and keeps the files of its work.
  have commit {work : PendingExec} {mid : Context} (atMid : mid.kernel = fresh)
      (ranC : (Execve.complete work).run mid = .ok (v,last)) :=
    complete_files (ctx := mid) (last := last) (work := work) (out := v)
      (task := Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) (atMid ▸ h1)
      (by rw [atMid]; exact who) (atMid ▸ refreshed) ph off ranC
  by_cases returned : ∃ value, v = .returns value
  · obtain ⟨value, rfl⟩ := returned
    rcases LinuxLemmas.Execve.Trace.execute_cases who row alone start ran with
      ⟨_, _, events, _⟩ | ⟨work, mid, atMid, _, ranC⟩
    · rw [events]; exact old
    · exact ((commit atMid ranC).1 value rfl).elim
  · have notReturn : ∀ value, v ≠ .returns value := fun value eq => returned ⟨value, eq⟩
    obtain ⟨alloc, space, path, opening, opened, file, _, _, _, _, _, _, _, _, _, _, work, mid,
        spaceAt, copied, openingAt, openRun, _, _, _, _, _, _, _, _, _, _, workIs, atMid, evMid, ranC⟩ :=
      LinuxLemmas.Execve.Values.execute_values (start ▸ who) (start ▸ row) (start ▸ alone) notReturn ran
    have engine := pathAt space alloc path (start ▸ spaceAt) (start ▸ copied)
    have tree : opening.kernel.fileSystem = s.external.fileSystem := by
      rcases openingAt with same | same <;> rw [same, start] <;> rfl
    have four : file.file = 4 := open_engine inv tree (engine ▸ openRun)
    have workFour : workFile work = 4 := by
      rcases workIs with ⟨rfl, _⟩ | rfl <;> exact four
    have atMid : mid.kernel = fresh := by
      show mid.kernel = s.external.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))
      rw [atMid, start]
    have after := (commit atMid ranC).2
    rw [workFour, evMid] at after
    exact after old

end ProvableZdr.Gate.Proof.Sub.ChildExec.Loader
