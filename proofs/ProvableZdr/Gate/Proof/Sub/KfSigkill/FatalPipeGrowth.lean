import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeGrowthEdges
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkResume
import ProvableZdr.Gate.Proof.Machine.Extra.WaitCallNumbersInv
import ProvableZdr.Gate.Proof.Sub.ChildExec.ClaimsKCopy
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalWriter
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ResumeOthersProof
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalFill
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # Pipe growth on a resumed write

A retry uses the description retained by the source wait. A pass that places a new byte may
block again. When the saved scalar wait has one byte left and zero written, that pass returns
one and the resume records it in the caller's parked context.
-/

namespace ProvableZdr.Gate.Proof.KfSigkill.FatalPipeGrowth
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet.Handlers Sub.KfFields

set_option maxHeartbeats 1600000 in
private theorem interrupt_kept (file : OpenFileId) (written : Nat) :
    Quiet.Handlers.Walk.Act PipeKept (Pipe.interruptWrite file written) := by
  apply Quiet.Handlers.Walk.Act.of_from
  intro k
  unfold Pipe.interruptWrite
  repeat' hwalk

private theorem read_kept (file : OpenFileId) (bs : List UserBuffer) (n : Nat) :
    Quiet.Handlers.Walk.Act PipeKept (Pipe.resumeRead file bs n) := by
  intro ctx last out ran
  unfold Pipe.resumeRead at ran
  obtain ⟨opened, id, _, _, pass⟩ := SinkResumeRead.getPipe_bind ran
  exact readPass_kept file opened id bs n false pass

/-- The held file, the target pipe, and the exact one-byte outcome of the retry body. -/
private theorem write_body {file : OpenFileId} {bs : List UserBuffer} {n done : Nat}
    {ctx last : Context} {out id byte}
    (run : (Pipe.resumeWrite file bs n done).run ctx = .ok (out, last))
    (absent : byte ∉ pbytes ctx.kernel id) (present : byte ∈ pbytes last.kernel id) :
    ∃ opened, ctx.kernel.openFiles.openFiles.get? file = some opened ∧ opened.target = .pipe id ∧
      (n = 1 → done = 0 → out = .returns 1 ∧ last.kernel.current = ctx.kernel.current) := by
  unfold Pipe.resumeWrite at run
  obtain ⟨opened, target, fileAt, pipe, pass⟩ := SinkResumeRead.getPipe_bind run
  have post := writePass_post file opened target bs n done false pass
  have hit : id = target := by
    exact Classical.byContradiction fun other => absent (post.1 id other byte present)
  subst target
  refine ⟨opened, fileAt, pipe, ?_⟩
  rintro one rfl
  obtain ⟨result, selected, _⟩ := post.2 one byte absent present
  exact ⟨result, selected⟩

/-- The release and driver sweep preserve the parked return register. -/
private theorem recorded_one {wait : Wait} {entry : SyscallEntry} {k committed released : KernelData}
    {u : KernelState} {tid : Tid} {old : KernelData} {events} (current : k.current = some tid)
    (record : Resume.Recorded wait entry k (.returns 1) committed)
    (release : (let final := {committed with current := Resume.restoredSelection old committed (.returns 1)}
      final.releaseOpenFilesChecked (wait.releaseOrder final.openFileHeld)) = .ok (released, events))
    (tasks : u.external.tasks = released.tasks) :
    (Contracts.Attempt.callValue u tid).map BitVec.toInt = some 1 := by
  cases record with
  | returns actor task _ selected row =>
    cases Option.some.inj (current.symm.trans selected)
    have atU : u.external.task? tid = some (Resume.returnedTask task entry wait 1) := by
      change u.external.tasks.get? tid = _
      rw [tasks, Extra.KernelStop.tasks_after_release release]
      change (k.setTask tid _).task? tid = _
      simp [task?_setTask]
    have parked : (Resume.returnedTask task entry wait 1).phase = .parked (entry.complete 1) := rfl
    simp only [Contracts.Attempt.callValue, atU, Option.bind_eq_bind, Option.bind_some, parked,
      Option.pure_def, Option.map_some, Contracts.Attempt.complete_rax]
    rfl

/-- A new byte on a resume identifies the caller and the retained description. The one-byte
conclusion uses only the saved wait and allows every outcome for a larger pass. -/
theorem resume_growth {s u : KernelState} {tid answers events}
    (mi : MachineInv s) (numbers : WaitCallNumbers s)
    (step : Engine.step P s (.resume tid answers) = .next u events)
    (id : PipeId) (byte : UInt8) (absent : byte ∉ pbytes s.external id)
    (present : byte ∈ pbytes u.external id) :
    GrowthAt ⟨s, .resume tid answers, u, events⟩ id := by
  obtain ⟨_, facts⟩ := mi.procs
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨r, ran, kernel⟩ := Contracts.Sink.resume_run_result step
  obtain ⟨g, m, task, entry, wait, pre, post, pipesAfter, found, blocked, trace, tables, pipesBefore⟩ :=
    SinkResume.trace_pipes ready mi.sockets (facts.waits tid) ran
  have gate := facts.waits tid task entry wait found blocked
  let c : Call := ⟨tid, (Engine.syscallNumber entry.context).toNat, Engine.syscallArguments entry.context,
    (Contracts.Attempt.callValue u tid).map BitVec.toInt⟩
  have seen : (Edge.mk s (.resume tid answers) u events).call = some c := by
    simp only [Edge.call, found, blocked, Option.bind_eq_bind, Option.bind_some]
    rfl
  have atFile (f : OpenFileId) (opened : OpenFile) (held : wait.references.head? = some f)
      (row : s.external.openFiles.openFiles.get? f = some opened) :
      (Edge.mk s (.resume tid answers) u events).callFile c = some opened := by
    simp only [Edge.callFile, found, Task.heldWait, blocked, Option.bind_eq_bind, Option.bind_some, held, row]
  have noChange (kept : u.external.pipes = s.external.pipes) : False :=
    absent (PipeKept.same kept id byte present)
  obtain @⟨op, ctx, mid, out, committed, es, chosen, start, body, record, release⟩ := trace
  have readyCtx : Files.DeliveryReady ctx.kernel := by
    rw [start]
    exact SinkResume.started_ready (by simpa only [KernelData.task?, pre.tasks] using found)
      ((Handled.of_quiet pre).ready ready)
  have first : ctx.kernel.pipes = s.external.pipes := by rw [start]; exact pipesBefore
  have notHere : byte ∉ pbytes ctx.kernel id := by rwa [pbytes_congr first]
  have here : byte ∈ pbytes mid.kernel id := by
    have recPipes : committed.pipes = mid.kernel.pipes := by cases record <;> rfl
    have yes : byte ∈ pbytes m id := PipeKept.same (kernel ▸ pipesAfter) id byte present
    exact PipeKept.same recPipes id byte (PipeKept.releaseOpenFilesChecked release id byte yes)
  have impossible (kept : PipeKept ctx.kernel mid.kernel) : False := notHere (kept id byte here)
  have written (f : OpenFileId) (bs : List UserBuffer) (n done : Nat)
      (exec : (Pipe.resumeWrite f bs n done).run ctx = .ok (out, mid))
      (held : wait.references.head? = some f) (nr : c.nr = 1 ∨ c.nr = 20)
      (scalar : ∀ f' b, wait = .pipeWrite f' b 1 0 → n = 1 ∧ done = 0) :
      GrowthAt ⟨s, .resume tid answers, u, events⟩ id := by
    obtain ⟨opened, row, target, one⟩ := write_body exec notHere here
    have files : ctx.kernel.openFiles = s.external.openFiles := by rw [start]; exact tables.openFiles
    refine ⟨c, opened, seen, nr, atFile f opened held (files ▸ row), target, ?_⟩
    intro _ _ t' e' f' b row' blocked'
    cases Option.some.inj (found.symm.trans row')
    obtain ⟨nOne, zero⟩ := scalar f' b (Task.Phase.blocked.inj (blocked.symm.trans blocked')).2
    obtain ⟨result, selected⟩ := one nOne zero
    subst out
    exact recorded_one (selected.trans (by rw [start]; rfl)) record release (kernel ▸ post.tasks)
  cases wait with
  | pipeWrite f b n done =>
    cases chosen <;> rename_i eq <;> cases eq
    · exact (impossible (interrupt_kept _ _ body)).elim
    · exact written f _ n done body rfl (numbers.pipeWrite found blocked)
        (fun _ _ eq => by cases eq; exact ⟨rfl, rfl⟩)
  | pipeWritev f bs n done =>
    cases chosen <;> rename_i eq <;> cases eq
    · exact (impossible (interrupt_kept _ _ body)).elim
    · exact written f bs n done body rfl (.inr (numbers.pipeWritev found blocked))
        (fun _ _ eq => nomatch eq)
  | pipeRead _ _ _ | pipeReadv _ _ _ =>
    cases chosen <;> rename_i eq <;> cases eq
    · exact (impossible (.same (SinkResumeRead.interruptRead_pipes body))).elim
    · exact (impossible (read_kept _ _ _ body)).elim
  | socket sw =>
    cases sw with
    | vsock vw =>
      cases vw with
      | connect _ =>
        cases chosen <;> rename_i eq <;> cases eq <;>
          exact (impossible (.same (SinkResumeVsock.pe_resumeConnect _ _ body))).elim
      | send _ | receive _ =>
        cases chosen <;> rename_i eq <;> cases eq <;>
          exact (impossible (.same (SinkResumeVsock.resumeTransfer _ _ _ readyCtx body).2)).elim
  | child _ _ _ | pause | sleep _ =>
    apply False.elim (noChange _)
    exact (Quiet.Retry.keptDescriptions step mi.pid1.noKvm
      (.inl (by simp only [Quiet.edgeFootprint, found, Option.bind_some, Task.heldWait, blocked]; rfl))).1
  | _ => exact gate.elim

/-- The `Quiet.Handlers` rows and the resume trace classify every edge at its own source. -/
theorem growth_at {h : List Edge} {w : Cursor} (e : Edge) (inv : Invariant installed h e.before w)
    (mi : MachineInv e.before) (numbers : WaitCallNumbers e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events) (id : PipeId) (byte : UInt8)
    (absent : byte ∉ Llama2c.pipeBytes e.before id) (present : byte ∈ Llama2c.pipeBytes e.after id) :
    GrowthAt e id := by
  have census : ∀ c, e.call = some c → c.nr ∈ gateReplyNumbers := fun _ seen =>
    (CallPolicy.source (d := e.decision) (u := e.after) (es := e.events) inv mi (mi.callSites inv) seen).replyNumber
  obtain ⟨s, d, u, es⟩ := e
  cases d with
  | reply _ => exact reply_growth _ rfl census step id byte absent present
  | resume _ _ => exact resume_growth mi numbers step id byte absent present
  | run _ => exact (absent (run_pipes step id byte present)).elim
  | schedule _ => exact (absent (schedule_pipes step id byte present)).elim
  | network _ _ => exact (absent (PipeKept.same (Quiet.network_frame step).2 id byte present)).elim
  | trigger _ _ => exact (absent (PipeKept.same (Quiet.trigger_frame step).2 id byte present)).elim
  | externalPipeEnd _ => external_pipe_end
  | reapExternal _ => exact (absent (PipeKept.same (Quiet.reapExternal_frame step).2.1 id byte present)).elim

/-- The tracked pre-exec writer sleeps with one byte left and zero previously placed. -/
private theorem preExec_wait {h s w u tid ans es c}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : (Edge.mk s (.resume tid ans) u es).call = some c)
    (child : c.tid ≠ pid1) (gate : childExecutable s c.tid ≠ some 4) (nr : c.nr = 1) :
    ∃ t e f b, s.external.task? tid = some t ∧ t.phase = .blocked e (.pipeWrite f b 1 0) := by
  obtain ⟨rfl, t, entry, wait, found, blocked, number, _, _⟩ :=
    Contracts.Attempt.call_resume (e := ⟨s, .resume tid ans, u, es⟩) rfl call
  obtain ⟨_, _, _, _, _, _, _, _, walk⟩ := Extra.ChildTrack.incarnation src.extra.childTrack
    inv.endpoint.refined.lifetime.domain child found
  rcases walk.last.1.2 gate _ _ _ found blocked with ⟨_, pause, _⟩ | ⟨_, _, f, _, form⟩
  · rw [pause, nr] at number
    contradiction
  · exact ⟨_, _, f, _, found, form ▸ blocked⟩

end ProvableZdr.Gate.Proof.KfSigkill.FatalPipeGrowth
