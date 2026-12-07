import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWriteAppend
import ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteInterrupt
import ProvableZdr.Gate.Proof.Sub.IoRetry.Frame

namespace ProvableZdr.Gate.Proof.Quiet.Handlers.PipeWriteQueue
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Sub.KfFields Sub.IoRetry Contracts.Attempt ReadTail

/-- The task observation after the retry uses the final task table. -/
def ObservedFill (tid : Tid) (id : PipeId) (k : KernelData) : Prop :=
  ∀ u : KernelState, u.external.tasks = k.tasks → (callValue u tid).map BitVec.toInt = some 1 → pbytes k id ≠ []

theorem ObservedFill.over {tid id} {k m : KernelData} (h : ObservedFill tid id k)
    (tasks : m.tasks = k.tasks) (pipes : m.pipes = k.pipes) : ObservedFill tid id m := by
  intro u post seen
  rw [pbytes_congr pipes]
  exact h u (post.trans tasks) seen

private theorem observed_return {u : KernelState} {tid task entry wait word}
    (row : u.external.task? tid = some (Resume.returnedTask task entry wait word))
    (seen : (callValue u tid).map BitVec.toInt = some 1) : word = 1 := by
  cases restart : Errno.restartCode? word <;>
    simp [callValue, row, Resume.returnedTask, restart, complete_rax] at seen
  exact BitVec.eq_of_toInt_eq seen

private theorem interrupt_ne_one (file : OpenFileId) {c l : Context} {out}
    (ran : (Pipe.interruptWrite file 0).run c = .ok (out,l)) : out ≠ .returns 1 := by
  unfold Pipe.interruptWrite at ran
  obtain ⟨_, _, _, _, step⟩ := SinkResumeRead.getPipe_bind ran
  obtain ⟨_, _, _, rest⟩ := Walk.run_bind_ok step
  suffices h : Rets (fun v : Outcome => v ≠ .returns 1) _ from h rest
  repeat' first
    | use_jp
    | peel_jp
    | with_reducible exact Rets.stop _
    | (with_reducible refine Rets.ret ?_; decide)
    | with_reducible refine Rets.bind (fun _ => ?_)
    | split

/-- On a one-byte retry, the recorded outcome selects the same task that issued the write.
Its held descriptor makes the final reference release empty. -/
theorem trace_fills (bodies : BodyFrames) {g m : KernelData} {tid task entry file addr opened id}
    (src : BodySource g tid task entry (.pipeWrite file addr 1 0))
    (valid : PipeBuffersValid g) (held : Retains g file)
    (lookup : g.openFiles.openFiles.get? file = some opened) (target : opened.target = .pipe id)
    (trace : Resume.RetryTrace g m tid task entry (.pipeWrite file addr 1 0)) : ObservedFill tid id m := by
  obtain @⟨op, ctx, mid, out, committed, events, chosen, start, body, record, release⟩ := trace
  have post := bodies src chosen start body
  have ready : Files.DeliveryReady ctx.kernel := start ▸ SinkResume.started_ready src.found src.ready
  have ok : PipeBuffersValid ctx.kernel := valid.congr (by rw [start]; rfl)
  have one (report : out = .returns 1) : pbytes mid.kernel id ≠ [] := by
    cases chosen <;> rename_i eq <;> cases eq
    · exact (interrupt_ne_one file body report).elim
    · obtain ⟨actual, p, row, pipe, pass⟩ := SinkResumeRead.getPipe_bind body
      have atFile : ctx.kernel.openFiles.openFiles.get? file = some opened := by rw [start]; exact lookup
      cases Option.some.inj (atFile.symm.trans row)
      cases OpenTarget.pipe.inj (pipe.symm.trans target)
      exact (writePass_queue _ _ _ _ _ _ _ ready ok pass).filled rfl report
  have tables : committed.fileTables = mid.kernel.fileTables := by cases record <;> rfl
  let final := {committed with current := Resume.restoredSelection g committed out}
  have pinned : final.openFileHeld file = true := (held.of_tables (tables.trans post.tables) (u := final)).held
  have after : m = final := by
    change final.releaseOpenFilesChecked ((Wait.pipeWrite file addr 1 0).releaseOrder final.openFileHeld) =
      .ok (m,events) at release
    simp only [Wait.releaseOrder,Wait.references,List.filter_cons,pinned,Bool.not_true,List.filter_nil,
      Bool.false_eq_true,↓reduceIte,KernelData.releaseOpenFilesChecked,List.foldlM_nil,pure,Except.pure,
      Except.ok.injEq,Prod.mk.injEq] at release
    exact release.1.symm
  obtain ⟨new, row, _, _, _, _, phase⟩ := post.self
  intro u tasks seen
  have rows : u.external.tasks = committed.tasks := by rw [tasks,after]
  have pipes : m.pipes = mid.kernel.pipes := by rw [after]; cases record <;> rfl
  rw [pbytes_congr pipes]
  cases record with
  | returns actor t value cur found =>
    obtain ⟨selected, _⟩ := phase
    cases Option.some.inj (cur.symm.trans selected)
    have atU : u.external.task? tid = some (Resume.returnedTask t entry (.pipeWrite file addr 1 0) value) := by
      change u.external.tasks.get? tid = _
      rw [rows]
      change (mid.kernel.setTask tid _).task? tid = _
      simp [task?_setTask]
    exact one (congrArg Outcome.returns (observed_return atU seen))
  | blocked t e reason cur ph =>
    obtain ⟨_, reason', waiting⟩ := phase
    have atU : u.external.task? tid = some new := by simpa only [KernelData.task?,rows] using row
    simp [callValue,atU,waiting] at seen
  | exits =>
    obtain ⟨_, work, exiting, _, _⟩ := phase
    have atU : u.external.task? tid = some new := by simpa only [KernelData.task?,rows] using row
    simp [callValue,atU,exiting] at seen

end ProvableZdr.Gate.Proof.Quiet.Handlers.PipeWriteQueue
