import ProvableZdr.Gate.Proof.Sub.ChildExec.PipeEvidence
import ProvableZdr.Gate.Proof.Sub.ChildExec.ExitFrame
import ProvableZdr.Gate.Proof.Machine.HistoryInduction
import ProvableZdr.Gate.Proof.Machine.Quiet.Footprint
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ReleasePipes
import ProvableZdr.Gate.Proof.Launch.AttemptMonitorHistory
import ProvableZdr.Gate.Proof.Machine.ChildResume
import ProvableZdr.Gate.Proof.Machine.ResumeTrace
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecPipes
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecFailPipes

/-!
# The setup frames of the exec's stdio pipes (`setupFrames`)

`SetupFramesLive` is `SetupFrames` (`Sub/ChildExec/PipeEvidence.lean`) with one more
premise: the child has a resume context before the edge (`Extra.taskResume?`). It excludes the
exit stages of a dying child, which are setup-to-setup edges because `Holds .setup` is vacuous
without a resume context, and it makes the child's setup row at the source carry its descriptors
of the two pipes.

`setup_resumable` supplies the premise in the context of `setup_calls`: the child is live at the end
of the walk (`live_of_executed` at the exec edge), exit is terminal (`ExitFrames.exitFrame`), an
outstanding child's row does not come back once gone (`ChildNoReturn`), no task is in `.exec`
(`ChildCases.noExecPhase`), and a live child is neither trapped nor in user mode while another task
is current (`ChildPhases`).

Open, as explicit hypotheses:
* `ChildPhases`, `ChildNoReturn`: model facts about phases at edge boundaries;
* `Pid1SetupCalls`: PID 1's calls while the child is in setup (site census);
* `FootprintFrameReached` (the pipe/open-file halves of `Quiet.FootprintFrame` at a reached source;
  the unrestricted form is FALSE) and the sealed file pages at invariant states.
-/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation.SetupFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Extra.ChildTrack
open Sub.ChildExec.Pipes (Pid1Reads)

/-! ## The statements -/

/-- `SetupFrames`, given that the child has a resume context before the edge. -/
def SetupFramesLive : Prop :=
  ∀ {pre : List Edge} {fork : Edge} {past : List Edge} {e : Edge} {tid : Tid}
    {p : AttemptChannels} {req : ByteArray} {j k : Fin 4} {w w' : Cursor},
    Birth pre fork tid p →
    Walk rules tid p fork.after past (.setup j) e.before →
    Changes tid (.setup j) e (.setup k) → Holds rules tid p (.setup k) e.after →
    pipeCall e.decision → Engine.step P e.before e.decision = .next e.after e.events →
    Invariant installed ((pre ++ [fork]) ++ past) e.before w →
    Invariant installed ((pre ++ [fork]) ++ past ++ [e]) e.after w' →
    Pid1Reads e.after p.output →
    (∃ r, Extra.taskResume? e.before tid = some r) →
    PreparedAt p.input p.output req e.before → PreparedAt p.input p.output req e.after

/-- Premise (model fact, phases at edge boundaries): a task other than PID 1 is never trapped,
and is in user mode only while current. Truth: `.trapped` is written only inside a `run` step
(`Attempt.run`'s trap), whose `Engine.trapped` finishes it in the same step (handler entry gives
`.user` on the current task, the forced kill gives `.exiting`); `.user` is set only on the task made
current (`schedule`, clone start, exec completion), and `schedule` parks the outgoing `.user` task. -/
def ChildPhases : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor} {t : Tid} {task : Task},
    Invariant installed h s w → t ≠ pid1 → s.external.task? t = some task →
    (∀ trap, task.phase ≠ .trapped trap) ∧ (task.phase = .user → s.external.current = some t)

/-- OPEN (model fact, child lifetime): while a child stays outstanding, its task row does not come
back once gone. Truth: a task row is created only by PID 1's positive `fork` reply, and PID 1
forks only with no child outstanding (`ForkSiteEmpty`; the bound cannot change while PID 1 is in
its `fork`), so that reply's history has no outstanding child. -/
def ChildNoReturn : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor} {d : Decision} {u : KernelState}
    {es : List Event} {t : Tid},
    Invariant installed h s w → t ≠ pid1 →
    outstandingChild h = some t → outstandingChild (h ++ [⟨s, d, u, es⟩]) = some t →
    Engine.step P s d = .next u es → s.external.task? t = none → u.external.task? t = none

/-- Premise (PID-1 site census, a corollary of `PostForkCalls`' `LaunchCall`
fields): while the child is in setup, each reply to PID 1 and each retry of
PID 1 keeps the pipes and the open descriptions (by its footprint), or is a `close`, or keeps the
queues of the attempt's input and output pipes and adds no writer of the input pipe (for a read of
the status pipe, `kill`, and the like). -/
def Pid1SetupCalls : Prop :=
  ∀ {pre : List Edge} {fork : Edge} {past : List Edge} {e : Edge} {tid : Tid}
    {p : AttemptChannels} {j : Fin 4} {w : Cursor},
    Birth pre fork tid p →
    Walk rules tid p fork.after past (.setup j) e.before →
    Invariant installed ((pre ++ [fork]) ++ past) e.before w →
    (∃ r, Extra.taskResume? e.before tid = some r) →
    e.actor = some pid1 → pipeCall e.decision →
    Engine.step P e.before e.decision = .next e.after e.events →
    ((Quiet.edgeFootprint e).pipes = false ∧ (Quiet.edgeFootprint e).openFiles = false) ∨
    (∃ c, e.call = some c ∧ c.nr = 3) ∨
    (Llama2c.pipeBytes e.after p.input = Llama2c.pipeBytes e.before p.input ∧
      Llama2c.pipeBytes e.after p.output = Llama2c.pipeBytes e.before p.output ∧
      (e.before.external.pipeHasWriter p.input = false →
        e.after.external.pipeHasWriter p.input = false))

/-! ## The child has a resume context during setup -/

/-- Absent or exiting. -/
private def Gone (s : KernelState) (t : Tid) : Prop :=
  ∀ task, s.external.task? t = some task → ∃ work, task.phase = .exiting work

private theorem before_inv {pre post : List Edge} {e : Edge} {t : KernelState} {w : Cursor}
    (inv : Invariant installed (pre ++ e :: post) t w) : ∃ v, Invariant installed pre e.before v := by
  obtain ⟨v, cut⟩ := inv.prefix pre.length e (by simp)
  exact ⟨v, by simpa using cut⟩

/-- One archived edge keeps the child gone while it stays outstanding. -/
private theorem gone_step (noReturn : ChildNoReturn) {pre post : List Edge} {e : Edge}
    {t : KernelState} {w : Cursor} {tid : Tid} (inv : Invariant installed (pre ++ e :: post) t w)
    (other : tid ≠ pid1) (bound : outstandingChild pre = some tid)
    (bound' : outstandingChild (pre ++ [e]) = some tid) (gone : Gone e.before tid) :
    Gone e.after tid := by
  obtain ⟨v, invAt⟩ := before_inv inv
  have step := (CallSetup.last_segment inv.reached).1
  intro task found
  cases was : e.before.external.task? tid with
  | none =>
    have absent := noReturn invAt other bound bound' step was
    rw [absent] at found
    cases found
  | some old =>
    obtain ⟨work, phase⟩ := gone old was
    exact Sub.ChildExec.ExitFrames.exitFrame (d := e.decision) invAt invAt.machineInv other step
      old work was phase task found

/-- Gone before an edge of the tail, gone at its end. -/
private theorem gone_rest (noReturn : ChildNoReturn) {s : KernelState} {w : Cursor}
    {pre : List Edge} {fork : Edge} {tid : Tid} (other : tid ≠ pid1) :
    ∀ (rest past : List Edge) (e : Edge),
      Invariant installed (pre ++ fork :: (past ++ e :: rest)) s w →
      (∀ j ≤ (past ++ e :: rest).length,
        outstandingChild ((pre ++ [fork]) ++ (past ++ e :: rest).take j) = some tid) →
      Gone e.before tid → Gone s tid := by
  intro rest
  induction rest with
  | nil =>
    intro past e inv current gone
    have full : pre ++ fork :: (past ++ [e]) = ((pre ++ [fork]) ++ past) ++ e :: [] := by
      simp [List.append_assoc]
    rw [full] at inv
    have bound := current past.length (by simp)
    have bound' := current (past.length + 1) (by simp)
    simp only [List.take_append, List.take_of_length_le (Nat.le_refl _),
      List.take_of_length_le (Nat.le_succ _), Nat.sub_self, List.take_zero, List.append_nil,
      Nat.add_sub_cancel_left, List.take_succ_cons] at bound bound'
    have after := gone_step noReturn inv other bound (by simpa [List.append_assoc] using bound') gone
    obtain ⟨_, path⟩ := CallSetup.last_segment inv.reached
    have state : e.after = s := by cases path; rfl
    exact state ▸ after
  | cons z zs ih =>
    intro past e inv current gone
    have full : pre ++ fork :: (past ++ e :: z :: zs) = ((pre ++ [fork]) ++ past) ++ e :: z :: zs := by
      simp [List.append_assoc]
    have inv' := full ▸ inv
    have bound := current past.length (by simp)
    have bound' := current (past.length + 1) (by simp)
    simp only [List.take_append, List.take_of_length_le (Nat.le_refl _),
      List.take_of_length_le (Nat.le_succ _), Nat.sub_self, List.take_zero, List.append_nil,
      Nat.add_sub_cancel_left, List.take_succ_cons] at bound bound'
    have after := gone_step noReturn inv' other bound (by simpa [List.append_assoc] using bound') gone
    obtain ⟨_, path⟩ := CallSetup.last_segment inv'.reached
    have state : e.after = z.before := by cases path; rfl
    exact ih (past ++ [e]) z (by simpa [List.append_assoc] using inv)
      (by simpa [List.append_assoc] using current) (state ▸ after)

/-- The premise of `SetupFramesLive` in the context of `setup_calls`: at a setup edge `e` of the
archived tail, the child has a resume context, given that it is live at the end of the tail
(`live_of_executed` at the exec edge) and stays outstanding along it. -/
theorem setup_resumable (phases : ChildPhases) (noReturn : ChildNoReturn)
    {h : List Edge} {s : KernelState} {w : Cursor} {pre : List Edge} {fork : Edge}
    {tail past rest : List Edge} {e : Edge} {tid : Tid} {p : AttemptChannels}
    (inv : Invariant installed h s w) (split : h = pre ++ fork :: tail)
    (at_ : tail = past ++ e :: rest) (birth : Birth pre fork tid p)
    (current : ∀ j ≤ tail.length, outstandingChild ((pre ++ [fork]) ++ tail.take j) = some tid)
    (live : ∃ task, s.external.task? tid = some task ∧ ∀ work, task.phase ≠ .exiting work) :
    ∃ r, Extra.taskResume? e.before tid = some r := by
  subst split at_
  have other : tid ≠ pid1 := by
    rintro rfl
    have := birth.2.1
    simp [pid1, ProcessId.leaderTid, ProcessId.namespaceInit] at this
  have full : pre ++ fork :: (past ++ e :: rest) = ((pre ++ [fork]) ++ past) ++ e :: rest := by
    simp [List.append_assoc]
  obtain ⟨v, invAt⟩ := before_inv (full ▸ inv)
  by_cases g : Gone e.before tid
  · obtain ⟨task, found, alive⟩ := live
    obtain ⟨work, ph⟩ := gone_rest noReturn other rest past e inv current g task found
    exact (alive work ph).elim
  · obtain ⟨task, found, notEx⟩ : ∃ task, e.before.external.task? tid = some task ∧
        ∀ work, task.phase ≠ .exiting work := by
      apply Classical.byContradiction
      intro none_
      apply g
      intro task found
      apply Classical.byContradiction
      intro noWork
      exact none_ ⟨task, found, fun work ph => noWork ⟨work, ph⟩⟩
    obtain ⟨noTrap, user⟩ := phases invAt other found
    have noExec := ChildCases.noExecPhase invAt.machineInv found
    unfold Extra.taskResume?
    simp only [found, Option.bind_eq_bind, Option.bind_some]
    cases ph : task.phase with
    | user => simp [user ph]
    | trapped trap => exact (noTrap trap ph).elim
    | exiting work => exact (notEx work ph).elim
    | exec => exact (noExec ph).elim
    | _ => simp

/-! ## The call of a PID-1 setup edge, and the read link -/

/-- A PID-1 reply or retry reports a call of PID 1 (the call part of the bridge): PID 1 is
never exiting (init is alive) nor starting (`Coverage.SavedCtx`), and a retried task is blocked. -/
theorem pid1_call {e : Edge} (mi : MachineInv e.before) (actor : e.actor = some pid1)
    (call : pipeCall e.decision) (step : Engine.step P e.before e.decision = .next e.after e.events) :
    ∃ c, e.call = some c ∧ c.tid = pid1 := by
  obtain ⟨s, d, u, es⟩ := e
  cases d with
  | reply answers =>
    change s.external.current = some pid1 at actor
    change Engine.step P s (.reply answers) = .next u es at step
    cases KernelFrame.reply mi step with
    | @syscall caller callRef r pending ran done_ allowed kept ready noRestore init common fork
        openRows ordinaryStorage devices metadata writerSettings stored timers exec exitGroup after =>
      obtain ⟨cur, _, _⟩ := pendingSyscall_lookup callRef
      cases Option.some.inj (cur.symm.trans actor)
      cases hc : (Edge.mk s (.reply answers) u es).call with
      | none => simp [Edge.call, actor, pending] at hc
      | some c =>
        refine ⟨c, rfl, ?_⟩
        simp [Edge.call, actor, pending] at hc
        rw [← hc]
    | @exit caller task work r current found phase ran done_ stage release notify stored timers
        outcome after =>
      cases Option.some.inj (current.symm.trans actor)
      obtain ⟨init, initAt, _, alive, _⟩ := mi.pid1.pid1Process.task
      cases Option.some.inj (found.symm.trans initAt)
      simp [Task.exitWork, phase] at alive
    | @start caller task ctx addr r current found phase ran done_ stores noStore started tasks
        groups stored timers rows =>
      cases Option.some.inj (current.symm.trans actor)
      have saved := mi.pid1Ctx.2 task found
      rw [phase] at saved
      exact saved.elim
  | resume t answers =>
    change some t = some pid1 at actor
    cases Option.some.inj actor
    change Engine.step P s (.resume pid1 answers) = .next u es at step
    obtain ⟨result, ran, rfl⟩ := Resume.resume_cases step
    obtain ⟨_, facts⟩ := mi.procs
    have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
    obtain ⟨_, _, task, _, _, _, _, found, blocked, _, _, _⟩ :=
      Resume.resume_trace_full ready mi.sockets (facts.waits pid1) ran
    cases hc : (Edge.mk s (.resume pid1 answers) {s with external := result.kernel} es).call with
    | none => simp [Edge.call, found, blocked] at hc
    | some c =>
      refine ⟨c, rfl, ?_⟩
      simp [Edge.call, found, blocked] at hc
      rw [← hc]
  | _ => exact call.elim

/-! ## The bridge -/

/-! Copy of `headerAt` and `Prepare`
(`proofs/ProvableZdr/Gate/Proof/Sub/Pid1OpenSites/Launch/Interface.lean`),
verbatim, in this namespace (the same bodies, so the two agree by `rfl`). -/

/-- The program counter of the last site header PID 1 stood on: that of `s` if `s` is at a
header, else that of the latest earlier state of the history that is. It refines `siteAt`,
which keeps only the site. -/
def headerAt (h : List Edge) (s : KernelState) : Option (BitVec 64) :=
  if (enterSite s).isSome then some s.RIP
  else h.foldl (fun pc e => if (enterSite e.before).isSome then some e.before.RIP else pc) none

/-- PID 1 is in the prepare code of the launch: it entered the launch at 0x400eb5 and has not
reached the clock sample, the fork call or the no-child cleanup since. -/
def Prepare (h : List Edge) (s : KernelState) : Prop :=
  headerAt h s = some 0x400eb5

/-- Explicit premise (PID-1 control flow): while the child is live in setup,
PID 1's replies and retries are at the launch site, past its prepare code. Truth: PID 1 entered the
launch site at the fork call (header 0x4037a5); the post-fork calls and their failure paths
(0x4057d3 to `Request::cleanup` at 0x400400) cross no other site header while the child lives. -/
def Pid1SetupSite : Prop :=
  ∀ {pre : List Edge} {fork : Edge} {past : List Edge} {e : Edge} {tid : Tid}
    {p : AttemptChannels} {j : Fin 4} {w : Cursor},
    Birth pre fork tid p →
    Walk rules tid p fork.after past (.setup j) e.before →
    Invariant installed ((pre ++ [fork]) ++ past) e.before w →
    (∃ r, Extra.taskResume? e.before tid = some r) →
    e.actor = some pid1 → pipeCall e.decision →
    Engine.step P e.before e.decision = .next e.after e.events →
    siteAt ((pre ++ [fork]) ++ past) e.before = .launch ∧
      ¬ Prepare ((pre ++ [fork]) ++ past) e.before

/-! ## The frames -/

/-- Explicit premise (model fact): PID 1 is never blocked in `close`. Rationale: a task
blocks only on its own pending call whose handler returns `.blocked` with that call's entry, and the
`close` handler (`Handler.returning`) never blocks. `Pid1SetupCalls`' `close` disjunct is stated
on the edge's call, which for a retry is the blocked entry; this excludes that case. -/
def Pid1NoBlockedClose : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor} {task : Task} {entry : SyscallEntry} {wait : Wait},
    Invariant installed h s w → s.external.task? pid1 = some task → task.phase = .blocked entry wait →
    (Engine.syscallNumber entry.context).toNat ≠ 3

theorem reader_of_reads {s : KernelState} {pipe : PipeId} (reads : Pid1Reads s pipe) :
    s.external.pipeHasReader pipe = true := by
  obtain ⟨n, file, at_, target, readable⟩ := reads
  unfold LinuxUserPrelude.descriptorFile? at at_
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at at_
  obtain ⟨_, _, _, _, _, _, fileAt⟩ := at_
  exact ExecPipes.reader_of_openFile fileAt target readable

/-- The four facts after an edge, from the two queues and the writer. -/
theorem prepared_of {s u : KernelState} {src dst : PipeId} {req : ByteArray}
    (prep : PreparedAt src dst req s) (reads : Pid1Reads u dst)
    (input : Llama2c.pipeBytes u src = Llama2c.pipeBytes s src)
    (output : Llama2c.pipeBytes u dst = Llama2c.pipeBytes s dst ∨ Llama2c.pipeBytes u dst = [])
    (writer : s.external.pipeHasWriter src = false → u.external.pipeHasWriter src = false) :
    PreparedAt src dst req u := by
  obtain ⟨closed, _, filled, empty⟩ := prep
  refine ⟨writer closed, reader_of_reads reads, input.trans filled, ?_⟩
  rcases output with same | gone
  · exact same.trans empty
  · exact gone

theorem prepared_of_tables {s u : KernelState} {src dst : PipeId} {req : ByteArray}
    (prep : PreparedAt src dst req s) (reads : Pid1Reads u dst)
    (pipes : u.external.pipes = s.external.pipes)
    (opened : u.external.openFiles.openFiles = s.external.openFiles.openFiles) :
    PreparedAt src dst req u :=
  prepared_of prep reads (pipeBytes_same (by rw [pipes])) (.inl (pipeBytes_same (by rw [pipes])))
    (by simp only [KernelData.pipeHasWriter, opened]; exact id)

/-- No new writer when every pipe description after was one before. -/
theorem no_writer_of_back {s u : KernelState} {pipe : PipeId}
    (back : ∀ {id f}, u.external.openFiles.openFiles.get? id = some f → f.target = .pipe pipe →
      s.external.openFiles.openFiles.get? id = some f)
    (closed : s.external.pipeHasWriter pipe = false) : u.external.pipeHasWriter pipe = false := by
  cases late : u.external.pipeHasWriter pipe with
  | false => rfl
  | true =>
    obtain ⟨id, f, opened, kind, mode⟩ := ExecPipes.openFile_of_writer late
    rw [ExecPipes.writer_of_openFile (back opened kind) kind mode] at closed
    cases closed

/-- While the child is present, a present task is PID 1 or the child (the process domain). -/
theorem actor_of_present {h : List Edge} {s : KernelState} {w : Cursor} {tid t : Tid}
    {task task' : Task} (inv : Invariant installed h s w) (other : tid ≠ pid1)
    (present : s.external.task? tid = some task) (found : s.external.task? t = some task') :
    t = pid1 ∨ t = tid := by
  have domain := inv.endpoint.refined.lifetime.domain
  have bound : outstandingChild h = some tid :=
    ((domain.task tid (Std.TreeMap.mem_iff_isSome_getElem?.mpr
      (Option.isSome_of_eq_some present))).resolve_left other).symm
  rcases domain.task t (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))
    with eq | eq
  · exact .inl eq
  · rw [bound] at eq
    exact .inr (Option.some.inj eq)

/-- A child in setup with a resume context runs the parent's image (its descriptor 5 is the output
pipe's write end, which the engine never holds there). -/
theorem setup_gate {s : KernelState} {tid : Tid} {p : AttemptChannels} {j : Fin 4} {r : Extra.Resume}
    (mi : MachineInv s) (other : tid ≠ pid1) (row : SetupRow s tid p j)
    (resume : Extra.taskResume? s tid = some r) : childExecutable s tid ≠ some 4 := by
  intro image
  obtain ⟨_, _, _, _, file, _⟩ := row r resume
  rcases mi.childFds.engine _ 5 _ other image file with «ends» | ⟨_, target, _⟩
  · simp [ChildStdio] at «ends»
  · rcases target with bad | bad <;> cases bad

/-- The child's pending call in setup: `dup2` at 0x400190, or after the third `dup2` one of the
four post-dup wrappers (`setresuid`, `setresgid`, `prlimit64`, `execve`). -/
theorem setup_number {s : KernelState} {tid : Tid} {p : AttemptChannels} {j : Fin 4}
    (mi : MachineInv s) (other : tid ≠ pid1) (held : Holds rules tid p (.setup j) s)
    (call : KernelData.PendingSyscall s.external tid) (gate : childExecutable s tid ≠ some 4) :
    (Engine.syscallNumber call.entry.context).toNat = 33 ∨
      (j.val = 3 ∧ (Engine.syscallNumber call.entry.context).toNat ∈ [119, 117, 302, 59]) := by
  have measured := mi.childCalls.gate.pending tid other call gate
  obtain ⟨issue, ip, row⟩ := measured.row
  have saved := (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs
    ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  have pcOf : (BitVec.add (BitVec.ofNat 64 issue.toNat) 2).toNat =
      call.entry.returnPoint.rip.toNat := by
    rw [show BitVec.ofNat 64 issue.toNat = issue by simp, ← ip]
  rcases held.1.1 _ saved with ⟨bad, _⟩ | ⟨_, _, _, pc, _⟩ | ⟨three, region⟩
  · cases bad
  · left
    have onlyDup : ∀ row ∈ Coverage.syscallRows,
        (BitVec.add (BitVec.ofNat 64 row.1) 2).toNat = 0x400192 → row.2 = 33 := by decide +kernel
    exact onlyDup _ row (pcOf.trans pc)
  · right
    refine ⟨three, ?_⟩
    rcases region with ⟨bad, _⟩ | ⟨w, mem, _, _, _, ⟨bad, _⟩ | ⟨_, pc, _⟩⟩
    · cases bad
    · cases bad
    · have table : ∀ row ∈ Coverage.syscallRows, ∀ w ∈ Extra.postWrappers,
          (BitVec.add (BitVec.ofNat 64 row.1) 2).toNat = w.sys + 2 → row.2 ∈ [119, 117, 302, 59] := by
        decide +kernel
      exact table _ row w mem (pcOf.trans pc)

/-- A checked release, with the released kernel fixed first. -/
theorem release_clean {k u : KernelData} {closing es}
    (ran : k.releaseOpenFileCheckedE closing = .ok (u, es)) (free : VM.NoKvm k)
    (sockets : OnlyVsockSockets k) : PipeStep k u ∧ VM.NoKvm u :=
  ⟨release_checked_pipe_step free sockets ran, (KernelFrame.release_checked_storage free sockets ran).free⟩

/-- The footprint of a reply is that of the caller's pending call. -/
theorem reply_footprint {s u : KernelState} {answers : List Syscalls.Answer} {es : List Event}
    {tid : Tid} {call : KernelData.PendingSyscall s.external tid}
    (cur : s.external.current = some tid) (pending : s.external.pendingSyscall? tid = some call) :
    Quiet.edgeFootprint ⟨s, .reply answers, u, es⟩ =
      Quiet.footprint (Engine.syscallNumber call.entry.context).toNat := by
  simp [Quiet.edgeFootprint, Edge.call, cur, pending]

/-- OPEN (model fact, a restatement of `Quiet.FootprintFrame`): an accepted step from
a reached state keeps the pipe and open-file tables its footprint claims. These are the two halves of
`Quiet.FootprintFrame` that the setup frames use, at a reached source. The unrestricted
`Quiet.FootprintFrame` is FALSE (a resume whose saved RAX disagrees with its blocked wait); a
reached source excludes that. -/
def FootprintFrameReached : Prop :=
  ∀ {h s w d u es}, Invariant installed h s w → Engine.step P s d = .next u es →
    Quiet.FilePagesSealed s.external → VM.NoKvm s.external →
    (∃ t, u.external.task? pid1 = some t ∧ t.exitWork = none) →
    ((Quiet.edgeFootprint ⟨s,d,u,es⟩).pipes = false → u.external.pipes = s.external.pipes) ∧
    ((Quiet.edgeFootprint ⟨s,d,u,es⟩).openFiles = false →
      u.external.openFiles.openFiles = s.external.openFiles.openFiles)

/-- The setup frames, from the footprint model fact at reached sources, the sealed file pages at
invariant states, PID 1's setup census and the no-blocked-close fact. -/
theorem setupFrames (frame : FootprintFrameReached)
    (sealed : ∀ {h s w}, Invariant installed h s w → Quiet.FilePagesSealed s.external)
    (pid1Calls : Pid1SetupCalls) (noClose : Pid1NoBlockedClose) : SetupFramesLive := by
  intro pre fork past e tid p req j k w w' birth walk changes held call step inv inv' reads live prep
  have other : tid ≠ pid1 := by
    rintro rfl
    have := birth.2.1
    simp [pid1, ProcessId.leaderTid, ProcessId.namespaceInit] at this
  have mi := inv.machineInv
  have tablesOf : (Quiet.edgeFootprint e).pipes = false → (Quiet.edgeFootprint e).openFiles = false →
      PreparedAt p.input p.output req e.after := by
    intro kp ko
    obtain ⟨kpipes, kopen⟩ := frame inv step (sealed inv) mi.pid1.noKvm
      (Quiet.init_alive inv'.machineInv.pid1.pid1Process)
    exact prepared_of_tables prep reads (kpipes kp) (kopen ko)
  obtain ⟨r0, resume0⟩ := live
  obtain ⟨task0, present⟩ : ∃ task, e.before.external.task? tid = some task := by
    cases h : e.before.external.task? tid with
    | none => simp [Extra.taskResume?, h] at resume0
    | some t => exact ⟨t, rfl⟩
  have gate := setup_gate mi other walk.last.2 resume0
  obtain ⟨s, d, u, es⟩ := e
  dsimp only at walk inv inv' reads resume0 prep held step changes present gate mi tablesOf
  cases d with
  | reply answers =>
    cases KernelFrame.reply mi step with
    | @syscall caller callRef r pending ran done_ allowed kept ready noRestore init common forkRows
        openRows ordinaryStorage devices metadata writerSettings stored timers exec exitGroup after =>
      obtain ⟨cur, found, _⟩ := pendingSyscall_lookup callRef
      have upipes := congrArg KernelData.pipes stored.fields
      change u.external.pipes = r.kernel.pipes at upipes
      have uopen : u.external.openFiles = r.kernel.openFiles := after.rows.opened
      rcases actor_of_present inv other present found with who | who
      · subst who
        rcases pid1Calls (e := ⟨s, .reply answers, u, es⟩) birth walk inv ⟨r0, resume0⟩ cur call step with
          ⟨kp, ko⟩ | ⟨c, seen, nr⟩ | ⟨inB, outB, wr⟩
        · exact tablesOf kp ko
        · simp [Edge.call, cur, pending] at seen
          have three : (Engine.syscallNumber callRef.entry.context).toNat = 3 := by
            rw [← seen] at nr; exact nr
          have nr3 : Engine.syscallNumber callRef.entry.context = 3 := BitVec.eq_of_toNat_eq three
          have which : LinuxUser.Syscalls.catalog.lookup 3 =
              some (LinuxUser.Syscalls.Handler.returning fun a =>
                LinuxUser.Syscalls.Files.Close.execute (LinuxUser.Syscalls.Files.Close.Arguments.decode a)) := rfl
          obtain ⟨_, last, space, post, body, _, sweep, result⟩ :=
            ProvableZdr.Gate.Proof.Files.dispatch_return which (nr3 ▸ ran)
          rcases ProvableZdr.Gate.Proof.Files.close_run_selected _ body with
            same | ⟨caller, file, events, curTask, released⟩
          · have lastClean : VM.NoKvm last.kernel := same ▸ mi.pid1.noKvm
            change Kvm.releaseUnheld space last = .ok ((), post) at sweep
            rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ lastClean.allKvmReferenced] at sweep
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
            exact prepared_of_tables prep reads (by rw [upipes, result, same]) (by rw [uopen, result, same])
          · obtain ⟨st, lastClean⟩ := release_clean released ⟨mi.pid1.noKvm.files, mi.pid1.noKvm.vms⟩
              mi.sockets
            change Kvm.releaseUnheld space last = .ok ((), post) at sweep
            rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ lastClean.allKvmReferenced] at sweep
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
            have callerAt : s.external.task? pid1 = some caller := by
              simpa [KernelData.currentTask?, cur] using curTask
            -- the child's description of the input pipe is held by the child's own table
            obtain ⟨_, _, _, input, _⟩ := walk.last.2 r0 resume0
            unfold LinuxUserPrelude.descriptorFile? at input
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at input
            obtain ⟨ctask, cfound, ctab, ctabAt, centry, cslot, cfile⟩ := input
            have apart : caller.fileTable ≠ ctask.fileTable := fun eq =>
              mi.childFds.own tid ctask caller other cfound callerAt eq.symm
            have kept := st.held cfile rfl (TwoProcessFrame.held_of_descriptor _
              ((TwoProcessFrame.erase_other_table s.external caller.fileTable ctask.fileTable _ apart).trans
                ctabAt) cslot)
            refine prepared_of prep reads
              (pipeBytes_same (by rw [upipes, result]; exact st.live kept rfl)) ?_ ?_
            · rcases st.queues p.output with row | gone
              · exact .inl (pipeBytes_same (by rw [upipes, result]; exact row))
              · exact .inr (pipeBytes_gone (by rw [upipes, result]; exact gone))
            · exact no_writer_of_back fun found target =>
                st.back (by rw [← result, ← uopen]; exact found) target
        · exact prepared_of prep reads inB (.inl outB) wr
      · subst caller
        obtain ⟨_, _, phase⟩ := pendingSyscall_lookup callRef
        rcases setup_number mi other walk.last callRef gate with dup | ⟨three, post⟩
        · have nr : Engine.syscallNumber callRef.entry.context = 33 := BitVec.eq_of_toNat_eq dup
          obtain ⟨small, src, dst, _, channels⟩ := pending_dup_stage walk.last callRef nr
          obtain ⟨_, _, err | ⟨_, placed⟩⟩ :=
            dup2_dispatch_result mi.pid1.noKvm mi.sockets small src dst (nr ▸ ran)
          · obtain ⟨_, same⟩ := err
            exact prepared_of_tables prep reads (by rw [upipes, same]) (by rw [uopen, same])
          · have cut : (pre ++ [fork]) ++ past = pre ++ fork :: past := by simp
            obtain ⟨v, atBirth⟩ := before_inv (pre := pre) (e := fork) (post := past) (cut ▸ inv)
            have statusHigh := (birth.statusFd_bounds atBirth atBirth.machineInv
              (CallSetup.last_segment (cut ▸ inv.reached)).1).1
            have next := channels.replaced small statusHigh cur mi.pid1.noKvm mi.sockets placed
            have input := next.input
            simp only [show j.val + 1 ≠ 0 from Nat.succ_ne_zero _, ↓reduceIte] at input
            unfold LinuxUserPrelude.descriptorFile? at input
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at input
            obtain ⟨_, _, _, _, _, _, inFile⟩ := input
            obtain ⟨tab, task, d, _, _, _, change⟩ := placed
            rcases change with same | ⟨id, evs, released⟩
            · exact prepared_of_tables prep reads (by rw [upipes, same]; rfl) (by rw [uopen, same]; rfl)
            · have st : PipeStep (s.external.modifyFileTable task.fileTable
                  (·.insert j ⟨d.entry.openFileId, false⟩)) r.kernel :=
                release_checked_pipe_step ⟨mi.pid1.noKvm.files, mi.pid1.noKvm.vms⟩ mi.sockets released
              refine prepared_of prep reads
                (pipeBytes_same (by rw [upipes]; exact st.live inFile rfl)) ?_ ?_
              · rcases st.queues p.output with row | gone
                · exact .inl (pipeBytes_same (by rw [upipes]; exact row))
                · exact .inr (pipeBytes_gone (by rw [upipes]; exact gone))
              · exact no_writer_of_back fun found target => st.back (by rw [← uopen]; exact found) target
        · have j3 : j = 3 := Fin.ext three
          subst j3
          simp only [List.mem_cons, List.not_mem_nil, or_false] at post
          have fp := reply_footprint (u := u) (es := es) (answers := answers) cur pending
          rcases post with n | n | n | n
          · exact tablesOf (by rw [fp, n]; rfl) (by rw [fp, n]; rfl)
          · exact tablesOf (by rw [fp, n]; rfl) (by rw [fp, n]; rfl)
          · exact tablesOf (by rw [fp, n]; rfl) (by rw [fp, n]; rfl)
          · have nr : Engine.syscallNumber callRef.entry.context = 59 := BitVec.eq_of_toNat_eq n
            by_cases out : ∃ ip sp, r.outcome = .executes ip sp
            · obtain ⟨ip, sp, out⟩ := out
              have hit : executed ⟨s, .reply answers, u, es⟩ tid = true := by
                rw [nr] at ran
                have ran' : Syscalls.execute s.external (59#64)
                    (Engine.syscallArguments callRef.entry.context) answers (Engine.cpuInfo P) = .ok r :=
                  ran
                simp [executed, Id.run, cur, found, phase, pending, nr]
                rw [ran']
                simp [out]; rfl
              obtain ⟨inB, outB⟩ := exec_pipe_queues mi walk.last hit step
              exact prepared_of prep reads inB outB (Extra.ChildTrack.exec_keeps_no_writer mi hit step)
            · have stays : ∀ ip sp, r.outcome ≠ .executes ip sp := fun ip sp h => out ⟨ip, sp, h⟩
              have rp := ExecFail.exec_fail_pipes callRef mi nr ran stays
              have files : FilesKept s.external u.external := (exec nr).trans after.child.files
              exact prepared_of prep reads (pipeBytes_same (by rw [upipes, rp]))
                (.inl (pipeBytes_same (by rw [upipes, rp]))) (Extra.ChildTrack.keeps_no_writer files)
    | @exit caller task work r current found phase ran done_ stage release notify stored timers
        outcome after =>
      rcases actor_of_present inv other present found with who | who
      · subst who
        obtain ⟨init, initAt, _, alive, _⟩ := mi.pid1.pid1Process.task
        cases Option.some.inj (found.symm.trans initAt)
        simp [Task.exitWork, phase] at alive
      · subst caller
        simp [Extra.taskResume?, found, phase] at resume0
    | @start caller task ctx addr r current found phase =>
      exact (inv.sourceFacts.extra.prefixRest.noStarting _ _ _ _ found phase).elim
  | resume t answers =>
    obtain ⟨result, ran, rfl⟩ := Resume.resume_cases step
    obtain ⟨_, facts⟩ := mi.procs
    have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
    obtain ⟨_, _, task, entry, wait, _, _, found, blocked, _, _, _⟩ :=
      Resume.resume_trace_full ready mi.sockets (facts.waits t) ran
    rcases actor_of_present inv other present found with who | who
    · subst who
      rcases pid1Calls (e := ⟨s, .resume pid1 answers, {s with external := result.kernel}, es⟩)
          birth walk inv ⟨r0, resume0⟩ rfl call step with
        ⟨kp, ko⟩ | ⟨c, seen, nr⟩ | ⟨inB, outB, wr⟩
      · exact tablesOf kp ko
      · simp [Edge.call, found, blocked] at seen
        subst seen
        exact (noClose inv found blocked nr).elim
      · exact prepared_of prep reads inB (.inl outB) wr
    · subst t
      have saved : Extra.taskResume? s tid =
          some ⟨true, entry.returnPoint.rip.toNat, entry.context⟩ := by
        simp [Extra.taskResume?, found, blocked]
      have position := walk.last.1.1 _ saved
      rcases walk.last.1.2 gate task entry wait found blocked with ⟨rip, _, _⟩ | ⟨rip, _, _⟩ <;>
        rcases position with ⟨bad, _⟩ | ⟨_, _, _, pc, _⟩ | ⟨_, region⟩
      all_goals first
        | cases bad
        | (simp only [rip] at pc; exact absurd pc (by decide))
        | (rcases region with ⟨bad, _⟩ | ⟨w, mem, _, _, _, ⟨bad, _⟩ | ⟨_, pc, _⟩⟩
           · cases bad
           · cases bad
           · simp only [rip] at pc
             have table : ∀ w ∈ Extra.postWrappers, w.sys + 2 ≠ 0x4001b6 ∧ w.sys + 2 ≠ 0x400170 := by decide
             exact absurd pc.symm (by first | exact (table w mem).1 | exact (table w mem).2))
  | _ => exact call.elim

end ProvableZdr.Gate.Proof.Sub.ExecIsolation.SetupFrames
