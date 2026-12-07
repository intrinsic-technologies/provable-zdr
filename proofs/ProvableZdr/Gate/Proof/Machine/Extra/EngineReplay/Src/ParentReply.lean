import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SrcPremises
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentWait
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExitingSinkProof
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentKillGroup
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkTurn
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Premises.SinkReaderHeld
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Premises.ParentPendingCalls
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkSlotLive
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentReplySites
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4Reply
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentWait
import ProvableZdr.Gate.Proof.Sub.MTruncate.WaitGone
import ProvableZdr.Gate.Contracts.Reply.WaitEvents
import ProvableZdr.Gate.Proof.Machine.Extra.SleepReturn
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentTime
import ProvableZdr.Gate.Contracts.Reply.SleepEvents
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ParentCloseFrame
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.CurrentInput
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SinkCloses

/-! # parentReply: PID 1's close, sleep and wait4 replies beside a live or exiting engine

`Src.parentCloseSleepWait : Src.ParentCloseSleepWaitSrc`, split by number:
* R1 `parentSleepReply` (230): `clock_nanosleep` blocks or returns; only PID 1's row, the clock and
  PID 1's own stack pages change.
* R2 `parentWaitReply` (61): with a child task present the group's exit status is unpublished, so
  `wait4` blocks or fails and never reaps (`pid1WaitScan` on the reply side).
* R3 `parentCloseReply` (3): PID 1 closes slot 2, 5 or 7 (`SinkCloses.liveCloseFd`), none of which
  names a socket, so the reply emits nothing. A description the close releases (the status pipe's
  write end after the engine's exec) is one no engine descriptor names; the parked mode reads it
  through `parkedView`'s `v.file`, and `parkedErase` rebases the parked witnesses. The engine's
  input pipe stays named by its slot 0 (`stdinAtCurrent`, from the engine's prefix safety) and the
  sink by PID 1's slot 4 (`sinkReaderAt`).
* R4 `parentCloseSleepWait safe`: the three-way dispatch. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs
open LinuxUserProofs.EngineProjection LinuxUserProofs.TwoProcessFrame

/-- `ParentCloseSleepWaitSrc` for one call number. -/
def ParentReplyAt (n : Nat) : Prop :=
  ∀ {h s w answers u es c}, Invariant installed h s w → SourceFacts h s →
    s.external.current = some pid1 → (∀ t, executed ⟨s,.reply answers,u,es⟩ t = false) →
    ¬ EngineFree s → (Edge.mk s (.reply answers) u es).call = some c → c.nr = n →
    Engine.step P s (.reply answers) = .next u es → EngineReplay (h ++ [⟨s,.reply answers,u,es⟩]) u

/-- A user switch is blind to the open-description table: rebasing both sides keeps it. -/
theorem userSwitch_openFiles {s u : KernelState} {a b : Tid} {o i : Task} {ctx : Machine.ThreadContext} {ev}
    (sw : UserSwitch s u a b o i ctx ev) (F : OpenFileTable) :
    UserSwitch {s with external := {s.external with openFiles := F}}
      {u with external := {u.external with openFiles := F}} a b o i ctx ev := by
  obtain ⟨silent,parked,active,tables,installed⟩ := sw
  refine ⟨silent,parked,active,?_,?_⟩
  · show ({u.external with openFiles := F} : KernelData) = _
    rw [tables]
  · have e := congrArg (fun k : KernelState => ({k with external := {u.external with openFiles := F}} : KernelState))
      installed
    exact e.trans rfl

/-- R3b (erasure). The parked mode reads the joint open descriptions only through the engine's own
descriptors (`OpenAgree`) and through `parkedView`, which compares the joint machine with the
switch state `parked`. Replacing the joint table by any `F` that agrees on every description the
engine's table names keeps the mode: `before` and `parked` are rebased to the same `F`.
`UserSwitch`, `ProfileEntry` (`LiveFiles`), `Child.At` and `HostControls` do not read the table.
In particular PID 1's release of a description no engine descriptor names (its status-pipe write
end after the engine's exec) keeps the mode. -/
theorem parkedErase {tid : Tid} {source left right : PipeId} {file : FileId} {j s : KernelState}
    {F : OpenFileTable}
    (mode : childSem tid source left right file (engineSocketView j) s)
    (parkedNow : ∃ ctx, (j.external.task? tid).map Task.phase = some (.parked ctx))
    (held : ∀ (t : Task) (tab : FileTable), j.external.task? tid = some t →
      j.external.fileTable? t.fileTable = some tab →
      ∀ (fd : DescriptorNumber) (e : DescriptorEntry), tab.descriptors[fd]? = some e →
        F.openFiles.get? e.openFileId = j.external.openFiles.openFiles.get? e.openFileId) :
    childSem tid source left right file
      (engineSocketView {j with external := {j.external with openFiles := F}}) s := by
  obtain ⟨ctx,phase⟩ := parkedNow
  cases mode with
  | user entry _ =>
    have active := entry.active
    rw [task_view,phase] at active
    cases active
  | syscall _ joint _ _ _ =>
    rw [task_view,phase] at joint
    cases joint
  | exited dying => exact .exited fun t row => dying t row
  | @parked before parked gate c parent gateContext template outLog f child different owned user away view
      controls frame boot ring valid entry files hostFacts cursor =>
    have away' := userSwitch_openFiles away F
    have view' : parkedView (engineSocketView {j with external := {j.external with openFiles := F}}) c source left f =
        parkedView (engineSocketView {parked with external := {parked.external with openFiles := F}}) c source left f := by
      have old := view
      simp only [parkedView,parkedTables,Prod.mk.injEq] at old ⊢
      obtain ⟨⟨a,b,d,e,g,k,_,m,n,_,_⟩,p,q⟩ := old
      have reads : ({j.external with openFiles := F} : KernelData).pipeHasReader left =
          ({parked.external with openFiles := F} : KernelData).pipeHasReader left := by
        have n' : j.external.pipes.get? left = parked.external.pipes.get? left := n
        unfold KernelData.pipeHasReader KernelData.pipe?
        dsimp only
        rw [n']
      exact ⟨⟨a,b,d,e,g,k,rfl,m,n,rfl,reads⟩,p,q⟩
    have entry' : ProfileEntry tid left right userReads (LiveFiles tid file)
        {before with external := {before.external with openFiles := F}} s :=
      ⟨⟨entry.view,⟨⟨⟨entry.ext.extra.repair.minimum,entry.ext.extra.repair.guardGap,
        entry.ext.extra.repair.selected⟩,⟨entry.ext.extra.inode.jointAllocated,entry.ext.extra.inode.soloAllocated,
        entry.ext.extra.inode.aliases⟩,entry.ext.extra.jointFds,entry.ext.extra.soloFds⟩,entry.ext.jointSelected,
        entry.ext.soloSelected,entry.ext.phase,entry.ext.faultAddress,entry.ext.sink,entry.ext.pages⟩,
        entry.nip,entry.cr2,entry.ce,entry.user⟩,entry.active⟩
    -- The engine's table is the same at `j`, `parked` and `before`.
    have jTask : j.external.task? tid =
        some {c.task with phase := .parked (Machine.ThreadContext.capture before)} := by
      have same : j.external.task? c.tid = parked.external.task? c.tid := congrArg (fun v => v.1.1) view
      rw [child] at same
      rw [same,away.parked]
    have jTable : j.external.fileTable? c.task.fileTable = some c.descriptors := by
      have same : j.external.fileTable? c.task.fileTable = parked.external.fileTable? c.task.fileTable :=
        congrArg (fun v => v.1.2.2.2.1) view
      rw [same,away.tables]
      exact owned.2.2.2.2.2.1
    have fields (id : OpenFileId) :
        (parked.external.openFiles.openFiles.get? id).map (fun f => (f.offset,f.status)) =
          (j.external.openFiles.openFiles.get? id).map (fun f => (f.offset,f.status)) := by
      have file := congrArg (fun v => (v.1.2.2.2.2.2.2.1 id).map (fun f : OpenFile => (f.offset,f.status))) view
      exact (view_file_fields parked id).symm.trans (file.symm.trans (view_file_fields j id))
    have files' : OpenAgree tid ({before.external with openFiles := F} : KernelData) s.external := by
      refine ⟨?_⟩
      intro jt st jtab stab fd se sf jtAt stAt jtable stable sslot sfile
      obtain ⟨je,jf,jslot,jfile,off,status⟩ := files.fromSolo jtAt stAt jtable stable sslot sfile
      have beforeTask : before.external.task? c.tid = some c.task := owned.2.1
      rw [child] at beforeTask
      cases Option.some.inj (jtAt.symm.trans beforeTask)
      cases Option.some.inj (jtable.symm.trans owned.2.2.2.2.2.1)
      have agree := held {c.task with phase := .parked (Machine.ThreadContext.capture before)} c.descriptors
        jTask jTable fd je jslot
      have was : before.external.openFiles.openFiles.get? je.openFileId =
          parked.external.openFiles.openFiles.get? je.openFileId := by
        rw [away.tables]
      have chain : (F.openFiles.get? je.openFileId).map (fun f : OpenFile => (f.offset,f.status)) =
          (before.external.openFiles.openFiles.get? je.openFileId).map (fun f : OpenFile => (f.offset,f.status)) := by
        rw [agree,← fields,was]
      rw [jfile,Option.map_some] at chain
      obtain ⟨g,hit,eq⟩ := Option.map_eq_some_iff.mp chain
      obtain ⟨go,gs⟩ := Prod.mk.inj eq
      exact ⟨je,g,jslot,hit,go.trans off,gs.trans status⟩
    exact .parked (before := {before with external := {before.external with openFiles := F}})
      (parked := {parked with external := {parked.external with openFiles := F}})
      child different owned user away' view' controls frame boot ring valid entry' files' hostFacts cursor

/-- The replay across a PID-1 reply whose call neither writes, forks, kills nor sets up the
pipes, emits nothing, keeps every other task row, group and image and the outstanding child, given
the transport of the current record's next source. -/
theorem pid1ReplyStep {h s w answers u es c} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (selected : s.external.current = some pid1)
    (noExec : ∀ t, executed ⟨s,.reply answers,u,es⟩ t = false)
    (seen : (Edge.mk s (.reply answers) u es).call = some c)
    (number : c.nr ≠ 1 ∧ c.nr ≠ 57 ∧ c.nr ≠ 62 ∧ c.nr ≠ 293)
    (silent : es = [])
    (peer : ∀ tid, tid ≠ pid1 → u.external.task? tid = s.external.task? tid)
    (groups : ∀ tid, tid ≠ pid1 → u.external.process? tid.toProcessId = s.external.process? tid.toProcessId)
    (image : ∀ tid, tid ≠ pid1 → childExecutable u tid = childExecutable s tid)
    (outSame : outstandingChild (h ++ [⟨s,.reply answers,u,es⟩]) = outstandingChild h)
    (source : ∀ {i q run joint b req weights loaded past solo}, Recorded h i q run joint →
      Current h i q run.tid → runqLaunch gateElf b req weights run loaded →
      ProjectionPrefix run joint loaded run.steps past solo → run.tid ≠ pid1 →
      NextSource run past s solo → NextSource run past u solo) :
    EngineReplay (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  subst silent
  have windows := Launch.strictWindowInv_monAt installed h
    (fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk))
  have onlyCall {c' : Call} (hc' : (Edge.mk s (.reply answers) u []).call = some c') :
      c'.nr ≠ 1 ∧ c'.nr ≠ 57 ∧ c'.nr ≠ 62 ∧ c'.nr ≠ 293 := by
    rw [seen] at hc'; cases hc'; exact number
  apply retainedRowsStepWith inv src.extra.replay
  · exact observe_rows _ _ (fun i q act idx => (windows.win.open_iff i q idx).mpr act)
      (fun c' hc' _ => ⟨(onlyCall hc').2.2.2,(onlyCall hc').2.1⟩)
  · intro tid out
    rw [outSame] at out
    exact out
  · intro tid t i _ _ _ _ act
    exact observe_active _ _ i act (fun c' hc' => (onlyCall hc').1)
  · intro tid t _ _ _ _ out
    rw [outSame]
    exact out
  · intro tid child _ win
    apply ignoredCut win
    · change Option.any _ _ = false
      rw [seen]
      simp [number.2.2.1]
    · exact noDeliveryOfRows rfl (peer tid child) (groups tid child)
  · exact noExec
  · intro tid t child row live img
    refine ⟨t,(peer tid child).symm.trans row,live,(image tid child) ▸ img,unkilled_congr (groups tid child),
      fun _ ctx ph => ⟨ctx,ph⟩⟩
  · intro tid lo picked
    have eq : pid1 = tid := by
      simp only [ChildSink.selected,selected,beq_iff_eq,Option.isNone_some,Bool.false_and,Bool.or_false,
        Option.some.injEq] at picked
      exact picked
    subst tid
    exact absurd lo (Nat.lt_irrefl 1)
  · intro i q run joint b req weights loaded past solo rec cur launch pre old
    have lo := ((inv.endpoint.refined.attempts.processes i q rec.attempt).child run.tid rec.channels.1).1
    have other : run.tid ≠ pid1 := by intro eq; rw [eq] at lo; exact Nat.lt_irrefl 1 lo
    have keep : appendSelected run ⟨s,.reply answers,u,[]⟩ = run := by
      simp [appendSelected,ChildSink.selected,selected,Ne.symm other]
    rw [keep]
    exact ⟨past,solo,pre,source rec cur launch pre other old⟩

section
open KfSigkill

/-- `parentKillGroupAgrees` without its pending kill, which its proof does not read: the group
status of the recorded engine in exit work agrees with its work's status. -/
theorem exitingGroupCode {h s w i q run joint t work} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (rec : Recorded h i q run joint) (row : s.external.task? run.tid = some t)
    (exiting : t.phase = .exiting work) :
    ((s.external.process? t.process).bind Process.groupExit).getD work.status = work.status := by
  have carried := SourceFacts.carried (X := fun _ k => ChildExitCommitments k.external)
    (fun _ loaded => ChildExitCommitments.boot loaded) (by
      intro past k cursor d u es prior facts old edge
      cases d with
      | reply => exact (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentKillGroup
          ProvableZdr.Gate.Proof.Extra.EngineReplay.reply) prior facts old edge
      | resume => exact ExitCommit.resume prior facts.machine old edge
      | schedule => exact old.schedule facts.machine edge
      | run => exact old.run facts.machine edge
      | trigger | externalPipeEnd | reapExternal => exact False.elim (KernelFrame.accepted facts.machine edge)
      | network =>
        have view := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view edge)
        change EngineProjection.withoutNetworkObjects u = EngineProjection.withoutNetworkObjects k at view
        apply old.setter
        apply SetterFrame.of_tables
        · simpa only [EngineProjection.withoutNetworkObjects] using congrArg (fun v : KernelState => v.external.tasks) view
        · simpa only [EngineProjection.withoutNetworkObjects] using congrArg (fun v : KernelState => v.external.processes) view) inv src
  have lo := ((inv.endpoint.refined.attempts.processes i q rec.attempt).child run.tid rec.channels.1).1
  have other : run.tid ≠ pid1 := fun eq => by rw [eq] at lo; exact Nat.lt_irrefl 1 lo
  obtain ⟨_,facts⟩ := src.machine.procs
  rw [facts.leaders _ _ row]
  have commit := carried other (work := work) (by rw [row]; simp [Task.exitWork,exiting])
  change (groupExitOf s.external run.tid).getD work.status = _
  rw [commit]
  rfl

end

/-- The sink of the current record still holds the bytes of its last selected edge
(`current_record_sink` with the proved `sinkReaderHeld`). -/
theorem currentSink {h s w i q run joint t} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (rec : Recorded h i q run joint) (cur : Current h i q run.tid) (row : s.external.task? run.tid = some t)
    {last : Edge} (atLast : run.steps.getLast? = some last) :
    Llama2c.pipeBytes s run.sink = Llama2c.pipeBytes last.after run.sink := by
  have keeps : ParentTurnKeepsSink := Sub.KfFields.SinkTurn.parentTurnKeepsSink Premises.sinkReaderHeld
  have output := current_record_sink keeps inv src rec cur row
  simp only [sinkAtEnd,atLast,Option.map_some,Option.getD_some] at output
  exact output.symm

/-- The next source of a current engine away from the processor survives a PID-1 reply that keeps
its row, the groups, the sink bytes, and while it is live its pipes, and that keeps its parked mode.
The paid-exit evidence of an engine in exit work is rebuilt: its sink still holds the last selected
edge's bytes and its work and group carry that edge's status. -/
theorem replySource {h s w i q run joint past solo u} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (rec : Recorded h i q run joint) (cur : Current h i q run.tid)
    (selected : s.external.current = some pid1) (other : run.tid ≠ pid1)
    (old : NextSource run past s solo)
    (row : u.external.task? run.tid = s.external.task? run.tid)
    (away : u.external.current ≠ some run.tid) (clear : u.external.notifyingChild = none)
    (processes : u.external.processes = s.external.processes)
    (sinkBytes : Llama2c.pipeBytes u run.sink = Llama2c.pipeBytes s run.sink)
    (input : ∀ t, s.external.task? run.tid = some t → (t.phase = .user ∨ ∃ ctx, t.phase = .parked ctx) →
      Llama2c.pipeBytes u run.source = Llama2c.pipeBytes s run.source)
    (output : ∀ t, s.external.task? run.tid = some t → t.exitWork = none →
      u.external.pipe? run.sink = s.external.pipe? run.sink ∧
        u.external.pipeHasReader run.sink = s.external.pipeHasReader run.sink)
    (rows : ∀ t, s.external.task? run.tid = some t → t.exitWork = none → FileRows run.tid run.source s u)
    (context : ∀ t ctx, s.external.task? run.tid = some t → t.phase = .parked ctx →
      runSem run (engineSocketView s) solo → runSem run (engineSocketView u) solo) :
    NextSource run past u solo := by
  have off : s.external.current ≠ some run.tid := by simp [selected,Ne.symm other]
  refine ⟨fun t found => old.live t (row.symm.trans found),?_,fun pending => (away pending.selected).elim,
    fun t en found => old.waits t en (row.symm.trans found),
    fun t cause found => old.trap t cause (row.symm.trans found),
    fun t found ph => (input t (row.symm.trans found) ph).trans (old.input t (row.symm.trans found) ph),
    fun t wk found => old.exitWork t wk (row.symm.trans found),?_,?_,
    fun t found live => (old.files t (row.symm.trans found) live).joint (rows t (row.symm.trans found) live)⟩
  · intro t found ph
    have prior := row.symm.trans found
    have sem := old.context t prior ph
    by_cases parked : ∃ ctx, t.phase = .parked ctx
    · obtain ⟨ctx,pk⟩ := parked
      exact context t ctx prior pk sem
    · cases sem with
      | user entry _ => exact (off entry.ext.jointSelected).elim
      | syscall _ _ _ rel _ => exact (off rel.ext.jointSelected).elim
      | exited dying => exact .exited fun t' r => dying t' (row.symm.trans r)
      | @parked before parked' gate c parent ctx template log f child _ _ _ swap view =>
        have task : s.external.task? c.tid = parked'.external.task? c.tid := congrArg (fun v => v.1.1) view
        rw [child,swap.parked,prior] at task
        cases task
        exact (parked ⟨_,rfl⟩).elim
  · intro last status atLast paid pending e start picked accepted
    obtain ⟨b,d,a,evs⟩ := e
    dsimp only at start
    subst b
    cases found : u.external.task? run.tid with
    | none =>
      exact (absentSource (run := run) (past := past) (solo := solo) found clear).paid last status atLast paid
        pending _ rfl picked accepted
    | some t =>
      have prior := row.symm.trans found
      cases work : t.exitWork with
      | none =>
        have seen' : Event.exit run.tid.toProcessId status ∈ past.flatMap Edge.events := by
          rw [paid]
          exact List.mem_append.mpr (.inr (List.mem_singleton.mpr rfl))
        obtain ⟨x,mem,hit'⟩ := List.mem_flatMap.mp seen'
        exact nomatch List.findSome?_eq_none_iff.mp (old.live t prior work x mem) _ hit'
      | some wk =>
        have ph : t.phase = .exiting wk := by
          cases phase : t.phase <;> simp [Task.exitWork,phase] at work
          cases work
          rfl
        refine ⟨sinkBytes.trans (currentSink inv src rec cur prior atLast),.work found ph ?_,?_⟩
        · intro ans decision
          dsimp only at decision
          subst decision
          simp [ChildSink.selected,clear] at picked
          exact (away picked).elim
        · intro t' w' found' phase'
          cases Option.some.inj (found.symm.trans found')
          cases Task.Phase.exiting.inj (ph.symm.trans phase')
          have code := savedExitStatus Sub.ChildReadEnds.ForkSlot.pid1ChildWaits Premises.parentPendingCalls
            inv src rec cur atLast pending prior ph
          refine ⟨code,?_⟩
          have group := exitingGroupCode inv src rec prior ph
          simp only [KernelData.process?,processes] at group ⊢
          exact group.trans code
  · intro t found live
    obtain ⟨pipe,reader⟩ := output t (row.symm.trans found) live
    exact (old.sinkPair (row.symm.trans found) live).joint pipe reader

/-! ## PID-1 handlers that grow PID 1's stack and edit PID 1's row

`wait4` beside another task and `clock_nanosleep` change nothing but PID 1's row, the clock and
PID 1's stack: a stack growth allocates fresh pages above the cursor and maps them into space 0.
Every page the parked engine maps lies below the cursor (`PageAlloc.peers`), so its bytes, the
model file's pages among them, survive. -/

/-- The kernel after a PID-1 handler that only grows PID 1's stack and edits PID 1's row and the
clock. -/
structure PeerFrame (k r : KernelData) : Prop where
  grown : ∃ g, KernelFrame.Grows k g ∧ r = {g with tasks := r.tasks, time := r.time}
  peers : ∀ id, id ≠ pid1 → r.task? id = k.task? id

/-- A stack growth keeps every page allocated before it and only moves the cursor up. -/
theorem growsRead {k g : KernelData} (growth : KernelFrame.Grows k g) :
    k.backing.nextPage ≤ g.backing.nextPage ∧ ∀ pb off, pb < k.backing.nextPage →
      off < BackingStore.pageSize → g.backing.read pb off = k.backing.read pb off := by
  apply growth.induct_state (A := fun v => k.backing.nextPage ≤ v.backing.nextPage ∧ ∀ pb off,
    pb < k.backing.nextPage → off < BackingStore.pageSize → v.backing.read pb off = k.backing.read pb off)
    ⟨Nat.le_refl _,fun _ _ _ _ => rfl⟩
  intro v id start count region _ prior
  obtain ⟨le,same⟩ := prior
  refine ⟨?_,fun pb off low bound => ?_⟩
  · rw [VM.stackGrowth_nextPage]
    exact Nat.le_trans le (Nat.le_add_right _ _)
  · exact (VM.stackGrowth_read_below _ id start count pb off _ _ (Nat.lt_of_lt_of_le low le) bound).trans
      (same pb off low bound)

/-- The tables a `PeerFrame` handler and the completion of its call keep. -/
theorem PeerFrame.tables {k r u : KernelData} (frame : PeerFrame k r) (stored : KernelFrame.Stored r u) :
    u.pipes = k.pipes ∧ u.openFiles = k.openFiles ∧ u.fileTables = k.fileTables ∧
      u.fsContexts = k.fsContexts ∧ u.fileSystem = k.fileSystem ∧ u.hostFacts = k.hostFacts ∧
      r.processes = k.processes ∧ r.current = k.current ∧ k.backing.nextPage ≤ u.backing.nextPage ∧
      ∀ pb off, pb < k.backing.nextPage → off < BackingStore.pageSize →
        u.backing.read pb off = k.backing.read pb off := by
  obtain ⟨g,growth,shape⟩ := frame.grown
  have grew := KernelStop.CopyGrowth.kernel_after_growth growth
  have su := stored.fields
  obtain ⟨cursor,read⟩ := growsRead growth
  have backing : u.backing = g.backing := by
    have a := congrArg KernelData.backing su
    have b := congrArg KernelData.backing shape
    exact a.trans b
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,by rw [backing]; exact cursor,
    fun pb off low bound => by rw [backing]; exact read pb off low bound⟩
  · have a := congrArg KernelData.pipes su; have b := congrArg KernelData.pipes shape
    have c := congrArg KernelData.pipes grew; exact a.trans (b.trans c)
  · have a := congrArg KernelData.openFiles su; have b := congrArg KernelData.openFiles shape
    have c := congrArg KernelData.openFiles grew; exact a.trans (b.trans c)
  · have a := congrArg KernelData.fileTables su; have b := congrArg KernelData.fileTables shape
    have c := congrArg KernelData.fileTables grew; exact a.trans (b.trans c)
  · have a := congrArg KernelData.fsContexts su; have b := congrArg KernelData.fsContexts shape
    have c := congrArg KernelData.fsContexts grew; exact a.trans (b.trans c)
  · have a := congrArg KernelData.fileSystem su; have b := congrArg KernelData.fileSystem shape
    have c := congrArg KernelData.fileSystem grew; exact a.trans (b.trans c)
  · have a := congrArg KernelData.hostFacts su; have b := congrArg KernelData.hostFacts shape
    have c := congrArg KernelData.hostFacts grew; exact a.trans (b.trans c)
  · have b := congrArg KernelData.processes shape; have c := congrArg KernelData.processes grew
    exact b.trans c
  · have b := congrArg KernelData.current shape; have c := congrArg KernelData.current grew
    exact b.trans c

/-- Completing PID 1's returned or blocked call keeps the groups and every other row, keeps PID 1
selected or deselects it, and keeps the host controls. -/
theorem pid1Completion {h s w answers r u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1) (pending : s.external.pendingSyscall? pid1 = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (shape : (∃ v, r.outcome = .returns v) ∨ r.outcome = .blocked)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) :
    (∀ tid, tid ≠ pid1 → u.external.task? tid = r.kernel.task? tid) ∧
      u.external.processes = r.kernel.processes ∧
      (u.external.current = r.kernel.current ∨ u.external.current = none) ∧
      ∀ template, HostControls template u s := by
  rcases shape with ⟨value,out⟩ | out
  · have parent := (Fields.Pid1.replyHandler inv mi call pending ran).1
    obtain ⟨caller,rfl⟩ := Contracts.Attempt.complete_returns out
      (fun t found => ⟨parent.quiet.not_pending found,(parent.settled t found).notify⟩) done_
    refine ⟨fun tid other => ?_,rfl,.inl rfl,fun _ => rfl⟩
    change (r.kernel.setTask pid1 _).task? tid = _
    rw [task?_setTask,ite_eq_right other.symm]
  · simp only [Engine.completeSyscall,out,Rseq.guardTransition] at done_
    repeat' first | contradiction | split at done_
    all_goals
      cases done_
      refine ⟨fun tid other => ?_,rfl,.inr rfl,fun _ => rfl⟩
      first
        | rfl
        | (change (r.kernel.modifyTask pid1 _).task? tid = _
           rw [Procs.task?_modifyTask,ite_eq_right other.symm])

/-- The parked engine's view across a PID-1 reply of a `PeerFrame` handler. -/
theorem replyParkedView {s u : KernelState} {r : KernelData} {c : Child} {source sink : PipeId} {t : Task}
    (frame : PeerFrame s.external r) (stored : KernelFrame.Stored r u.external)
    (space : ∀ sid, sid ≠ ⟨0⟩ → r.space? sid = s.external.space? sid)
    (tasks : ∀ tid, tid ≠ pid1 → u.external.task? tid = r.task? tid)
    (processes : u.external.processes = r.processes) (alloc : PageAlloc s.external)
    (other : c.tid ≠ pid1) (task : s.external.task? c.tid = some t) (sid : t.space = c.task.space)
    (vm : s.external.space? c.task.space = some c.space) :
    parkedView (engineSocketView u) c source sink (.unknown none) =
      parkedView (engineSocketView s) c source sink (.unknown none) := by
  obtain ⟨pipes,files,tables,fs,tree,_,groups,_,_,read⟩ := frame.tables stored
  obtain ⟨nz,below⟩ := alloc.peers c.tid t other task
  have engine : c.task.space ≠ ⟨0⟩ := sid ▸ nz
  have uSpace : u.external.space? c.task.space = s.external.space? c.task.space :=
    (congrArg (fun k : KernelData => k.space? c.task.space) stored.fields).trans (space _ engine)
  have uTask : u.external.task? c.tid = s.external.task? c.tid := (tasks _ other).trans (frame.peers _ other)
  have uGroup : u.external.process? c.task.process = s.external.process? c.task.process := by
    simp only [KernelData.process?,processes,groups]
  have memory : LinuxUserProofs.Memory.byte c.space u.external.backing =
      LinuxUserProofs.Memory.byte c.space s.external.backing := by
    funext a
    unfold LinuxUserProofs.Memory.byte
    cases loc : LinuxUserProofs.Memory.location c.space a with
    | none => rfl
    | some cell =>
      obtain ⟨pb,off⟩ := cell
      have raw := VM.location_backing_page loc
      have low := below c.space (by rw [sid]; exact vm) _ pb raw
      exact read pb off low (LinuxUserProofs.Memory.location_offset _ _ _ _ loc)
  simp only [parkedView,parkedTables,Prod.mk.injEq]
  refine ⟨⟨uTask,uGroup,uSpace,?_,?_,tree,?_,?_,?_,?_,?_⟩,memory,rfl⟩
  · simp only [EngineProjection.engineSocketView,EngineProjection.withoutNetworkObjects,KernelData.fileTable?,tables]
  · simp only [EngineProjection.engineSocketView,EngineProjection.withoutNetworkObjects,KernelData.fsContext?,fs]
  · simp only [EngineProjection.engineSocketView,files]
  · simp only [EngineProjection.engineSocketView,EngineProjection.withoutNetworkObjects,KernelData.pipe?,pipes]
  · simp only [EngineProjection.engineSocketView,EngineProjection.withoutNetworkObjects,KernelData.pipe?,pipes]
  · simp only [EngineProjection.engineSocketView,KernelData.pipeHasWriter,files]
  · simp only [EngineProjection.engineSocketView,KernelData.pipeHasReader,files,KernelData.pipe?,pipes]

/-- The parked engine's mode across a PID-1 reply of a `PeerFrame` handler. -/
theorem replyContext {s u : KernelState} {r : KernelData} {run : ChildRun} {solo : KernelState}
    (mi : MachineInv s) (frame : PeerFrame s.external r) (stored : KernelFrame.Stored r u.external)
    (space : ∀ sid, sid ≠ ⟨0⟩ → r.space? sid = s.external.space? sid)
    (tasks : ∀ tid, tid ≠ pid1 → u.external.task? tid = r.task? tid)
    (processes : u.external.processes = r.processes)
    (controls : ∀ template, HostControls template u s)
    (other : run.tid ≠ pid1) (off : s.external.current ≠ some run.tid)
    (old : runSem run (engineSocketView s) solo) : runSem run (engineSocketView u) solo := by
  obtain ⟨_,_,_,_,_,host,_,_,cursor,_⟩ := frame.tables stored
  cases old with
  | user entry _ => exact (off entry.ext.jointSelected).elim
  | syscall _ _ _ rel _ => exact (off rel.ext.jointSelected).elim
  | exited dying =>
    exact .exited fun t row => dying t (((tasks _ other).trans (frame.peers _ other)).symm.trans row)
  | @parked before parked gate c parent ctx template log f child different owned user away view kept frame'
      boot ring valid entry files hostFacts cursor' =>
    have task : s.external.task? c.tid =
        some {c.task with phase := .parked (Machine.ThreadContext.capture before)} := by
      have same : s.external.task? c.tid = parked.external.task? c.tid := congrArg (fun v => v.1.1) view
      rw [same,child,away.parked]
    have vm : s.external.space? c.task.space = some c.space := by
      have same : s.external.space? c.task.space = parked.external.space? c.task.space :=
        congrArg (fun v => v.1.2.2.1) view
      rw [same,away.tables]
      exact owned.2.2.2.2.1
    have previous : parkedView (engineSocketView s) c run.source run.sink (.unknown none) =
        parkedView (engineSocketView parked) c run.source run.sink (.unknown none) :=
      by
      have tables := congrArg Prod.fst view
      have memory := congrArg (fun v => v.2.1) view
      exact Prod.ext tables (Prod.ext memory rfl)
    have now := replyParkedView (source := run.source) (sink := run.sink) frame stored space tasks processes
      mi.peerPages.2 (child ▸ other) task rfl vm
    exact .parked child different owned user away (now.trans previous) (Eq.trans (controls template) kept) frame'
      boot ring valid entry files (host.trans hostFacts) (Nat.le_trans cursor' cursor)

section
open LinuxUser.Syscalls

/-- PID 1's `wait4` beside another task grows PID 1's stack and blocks or returns: a reap needs a
zombie child, and the only other group is that of a live task. -/
theorem waitPeerFrame {s : KernelState} {raw answers cpu r} (mi : MachineInv s)
    (current : s.external.current = some pid1) (present : ∃ x t, x ≠ pid1 ∧ s.external.task? x = some t)
    (ran : Syscalls.execute s.external 61 raw answers cpu = .ok r) :
    PeerFrame s.external r.kernel ∧ ((∃ v, r.outcome = .returns v) ∨ r.outcome = .blocked) := by
  obtain ⟨_,procs⟩ := mi.procs
  let Q := fun (out : LinuxUser.Syscalls.Outcome) (c : KernelData) => ((∃ v, out = .returns v) ∨ out = .blocked) ∧
    ∃ g, KernelFrame.Grows s.external g ∧ c = {g with tasks := c.tasks} ∧
      ∀ id, id ≠ pid1 → c.task? id = s.external.task? id
  have rows {g} (growth : KernelFrame.Grows s.external g) (id) : g.task? id = s.external.task? id := by
    simp only [KernelData.task?,growth.quiet.tasks]
  have scan (target addr usage nohang) : Execs.Outcomes (KernelFrame.Grows s.external) Q
      ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait) target addr usage nohang) := by
    rintro ctx last out growth op
    cases Procs.WaitCall.scan op with
    | unchanged v same => exact ⟨.inl ⟨v,rfl⟩,ctx.kernel,growth,by rw [same],fun id _ => by rw [same]; exact rows growth id⟩
    | parked blockRun =>
      obtain ⟨blocked,id,old,en,active,_,_,change⟩ := Contracts.Attempt.block_run_frame blockRun
      cases Option.some.inj (active.symm.trans (growth.quiet.current.trans current))
      refine ⟨.inr blocked,ctx.kernel,growth,by rw [change]; rfl,fun i ne => ?_⟩
      rw [change,task?_setTask,ite_eq_right (Ne.symm ne)]
      exact rows growth i
    | reaped v caller id g account cur grp par dead copies =>
      exfalso
      have grew := KernelStop.CopyGrowth.kernel_after_growth growth
      have grpS : s.external.process? id = some g := by
        have := congrArg (fun k => k.process? id) grew; exact this.symm.trans grp
      have parS : s.external.parentProcess? g = some caller.process := by
        have := congrArg (fun k => k.parentProcess? g) grew; exact this.symm.trans par
      have other := Procs.WaitCall.nonInit procs.initParent grpS parS
      have gone := ProcessDomain.departed procs.tasks procs.groups grpS dead
      have domain := Procs.domain_of_child_group (id := id.leaderTid) procs
        (fun eq => other (congrArg Tid.toProcessId eq)) grpS
      obtain ⟨x,t,ne,row⟩ := present
      have mem := Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row)
      rcases domain.task x mem with me | childKey
      · exact ne me
      · cases Option.some.inj childKey
        exact gone mem
  have body : Execs.Outcomes (KernelFrame.Grows s.external) Q (Wait4.execute raw) := by
    unfold Wait4.execute
    repeat' (try dsimp only) <;> (try simp only [pure_bind]) <;> first
      | with_reducible exact scan ..
      | with_reducible apply Execs.Outcomes.ret (fun g growth =>
          ⟨.inl ⟨_,rfl⟩,g,growth,rfl,fun id _ => rows growth id⟩)
      | with_reducible apply Execs.Outcomes.stop_bind
      | with_reducible apply Execs.Outcomes.stop
      | split
  obtain ⟨last,execute,_,_,release⟩ := Cleanup.OpenEvents.dispatch_outcome_release
    (body := fun raw => growingStacks (Wait4.execute raw)) rfl ran
  obtain ⟨outcome,g,growth,shape,peers⟩ := KernelFrame.stack_retries (Q := Q)
    (ctx := ⟨s.external,answers,[],none,cpu⟩) (fun grew op => body grew op) execute
  have grew := KernelStop.CopyGrowth.kernel_after_growth growth
  have free : VM.NoKvm last.kernel := by
    have files : last.kernel.openFiles = s.external.openFiles := by
      have a := congrArg KernelData.openFiles shape; have b := congrArg KernelData.openFiles grew
      exact a.trans b
    have kvm : last.kernel.drivers.kvm = s.external.drivers.kvm := by
      have a := congrArg (fun k : KernelData => k.drivers.kvm) shape; have b := congrArg (fun k : KernelData => k.drivers.kvm) grew
      exact a.trans b
    exact ⟨by rw [files]; exact mi.pid1.noKvm.files,by rw [kvm]; exact mi.pid1.noKvm.vms⟩
  rw [release free]
  exact ⟨⟨⟨g,growth,by rw [shape]⟩,peers⟩,outcome⟩

/-- PID 1's `clock_nanosleep` grows PID 1's stack, may sample the clock and edits only PID 1's row
before it blocks or returns. -/
theorem sleepPeerFrame {s : KernelState} {answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1)
    (ran : Syscalls.execute s.external 230 (Engine.syscallArguments call.entry.context) answers
      (Engine.cpuInfo P) = .ok r) :
    PeerFrame s.external r.kernel ∧ ((∃ v, r.outcome = .returns v) ∨ r.outcome = .blocked) := by
  have rows {g} (growth : KernelFrame.Grows s.external g) (id) : g.task? id = s.external.task? id := by
    simp only [KernelData.task?,growth.quiet.tasks]
  obtain ⟨_,body,_,_,_⟩ := Cleanup.OpenEvents.dispatch_outcome_release
    (body := fun raw => growingStacks (Time.Nanosleep.execute (.decode raw))) rfl ran
  have shape : (∃ v, r.outcome = .returns v) ∨ r.outcome = .blocked := by
    apply KernelFrame.stack_retries (Q := fun out _ => (∃ v, out = .returns v) ∨ out = .blocked) _ body
    intro ctx last out _ run
    exact (privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.sleep_outcomes) _ run
  refine ⟨?_,shape⟩
  rcases shape with ⟨_,returned⟩ | blocked
  · have growth := KernelStop.catalog_return_growth (body := fun raw => Time.Nanosleep.execute (.decode raw))
      rfl mi.pid1.noKvm (fun h => (KernelStop.sleep_return_facts _ h).1) ran returned
    exact ⟨⟨r.kernel,growth,rfl⟩,fun id _ => rows growth id⟩
  · obtain ⟨grown,_,growth,sleep⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.SleepReply
      ProvableZdr.Gate.Proof.Extra.KernelStop.sleep_handler_rows) call ran blocked
    refine ⟨⟨grown,growth,(privconst% ProvableZdr.Gate.Proof.Machine.Extra.SleepReply
      ProvableZdr.Gate.Proof.Extra.KernelStop.SleepRows.fields) sleep⟩,fun id ne => ?_⟩
    rw [(privconst% ProvableZdr.Gate.Proof.Machine.Extra.SleepReply
      ProvableZdr.Gate.Proof.Extra.KernelStop.SleepRows.peers) sleep id ne]
    exact rows growth id

end

/-- The replay across PID 1's returned or blocked reply of a `PeerFrame` handler that keeps the engine
spaces, emits nothing and keeps the outstanding child. -/
theorem peerFrameReply {h s w answers u es c r} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (selected : s.external.current = some pid1)
    (noExec : ∀ t, executed ⟨s,.reply answers,u,es⟩ t = false)
    (seen : (Edge.mk s (.reply answers) u es).call = some c)
    (number : c.nr ≠ 1 ∧ c.nr ≠ 57 ∧ c.nr ≠ 62 ∧ c.nr ≠ 293)
    (call : KernelData.PendingSyscall s.external pid1) (pending : s.external.pendingSyscall? pid1 = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) (stored : KernelFrame.Stored r.kernel u.external)
    (frame : PeerFrame s.external r.kernel) (shape : (∃ v, r.outcome = .returns v) ∨ r.outcome = .blocked)
    (space : ∀ sid, sid ≠ ⟨0⟩ → r.kernel.space? sid = s.external.space? sid)
    (silent : es = []) (step : Engine.step P s (.reply answers) = .next u es)
    (outSame : (∀ tid, tid ≠ pid1 → u.external.task? tid = s.external.task? tid) →
      outstandingChild (h ++ [⟨s,.reply answers,u,es⟩]) = outstandingChild h) :
    EngineReplay (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  have mi := src.machine
  have pk := src.extra.prefixData mi
  obtain ⟨peerC,procC,curC,hostC⟩ := pid1Completion inv mi call pending ran shape done_
  obtain ⟨pipes,files,tables,_,_,_,groups,rCur,_,_⟩ := frame.tables stored
  have peer (tid) (ne : tid ≠ pid1) : u.external.task? tid = s.external.task? tid :=
    (peerC tid ne).trans (frame.peers tid ne)
  have uProc : u.external.processes = s.external.processes := procC.trans groups
  have uSpace (sid : AddressSpaceId) (ne : sid ≠ ⟨0⟩) : u.external.space? sid = s.external.space? sid :=
    (congrArg (fun k : KernelData => k.space? sid) stored.fields).trans (space sid ne)
  have away (tid) (ne : tid ≠ pid1) : u.external.current ≠ some tid := by
    intro at_
    rcases curC with same | gone
    · rw [same,rCur,selected] at at_
      exact ne (Option.some.inj at_).symm
    · rw [gone] at at_
      cases at_
  obtain ⟨_,afterFacts⟩ := Fields.Procs.step_reply inv mi step
  apply pid1ReplyStep inv src selected noExec seen number silent peer
  · intro tid _
    simp only [KernelData.process?,uProc]
  · intro tid ne
    cases found : s.external.task? tid with
    | none => simp only [childExecutable,peer tid ne,found,Option.bind_none]
    | some t =>
      have same := uSpace t.space (pk.peer_space_ne_zero ne found)
      simp only [childExecutable,peer tid ne,found,Option.bind_some,same]
  · exact outSame peer
  · intro i q run joint b req weights loaded past solo rec cur launch pre other old
    exact replySource inv src rec cur selected other old (peer _ other) (away _ other)
      afterFacts.noNotification uProc
      (by simp only [Llama2c.pipeBytes,KernelData.pipe?,pipes])
      (fun _ _ _ => by simp only [Llama2c.pipeBytes,KernelData.pipe?,pipes])
      (fun _ _ _ => ⟨by simp only [KernelData.pipe?,pipes],by simp only [KernelData.pipeHasReader,files,KernelData.pipe?,pipes]⟩)
      (fun _ _ _ => .ofTables (congrArg (Option.map Task.fileTable) (peer _ other)) tables files pipes)
      (fun _ _ _ _ sem => replyContext mi frame stored space peerC procC hostC other
        (by rw [selected]; exact fun eq => other (Option.some.inj eq).symm) sem)

/-- R1. PID 1's `clock_nanosleep` reply: it blocks or returns and only PID 1's row, the clock and PID 1's
stack pages change. -/
theorem parentSleepReply : ParentReplyAt 230 := by
  intro h s w answers u es c inv src selected noExec _ seen nr step
  have mi := src.machine
  have pk := src.extra.prefixData mi
  obtain ⟨call,c',pending,seen',who,num⟩ := observedParentReply mi selected step
  cases Option.some.inj (seen'.symm.trans seen)
  have number : Engine.syscallNumber call.entry.context = 230 := BitVec.eq_of_toNat_eq (num.symm.trans nr)
  cases KernelFrame.reply mi step with
  | @syscall tid call' r pending' ran done_ _ _ _ _ _ _ _ _ _ _ _ _ stored =>
    obtain rfl := Option.some.inj (call'.selected.symm.trans selected)
    cases Option.some.inj (pending'.symm.trans pending)
    have ran230 : Syscalls.execute s.external 230 (Engine.syscallArguments call.entry.context) answers
        (Engine.cpuInfo P) = .ok r := number ▸ ran
    obtain ⟨frame,shape⟩ := sleepPeerFrame mi call ran230
    apply peerFrameReply inv src selected noExec seen ⟨by omega,by omega,by omega,by omega⟩ call pending ran
      done_ stored frame shape (Sub.ChildExecPath.parent_time_handler mi pk.bssValid call (.inr number) ran).space
      (Contracts.Reply.sleep_reply_events inv ran230 done_) step
    intro _
    rw [outstandingChild_snoc]
    unfold childAfter
    rw [seen]
    dsimp only
    simp only [who,nr,ne_eq,not_true_eq_false,↓reduceIte]
  | exit _ cur hit ph | start cur hit ph =>
    obtain rfl := Option.some.inj (cur.symm.trans selected)
    have good := (src.machine.pid1.settled _ hit).phase
    rw [ph] at good
    exact good.elim

/-- R2. PID 1's `wait4` reply: it blocks or fails; a reap is impossible while a child task exists. -/
theorem parentWaitReply : ParentReplyAt 61 := by
  intro h s w answers u es c inv src selected noExec occupied seen nr step
  have mi := src.machine
  have pk := src.extra.prefixData mi
  have present : ∃ x t, x ≠ pid1 ∧ s.external.task? x = some t := by
    apply Classical.byContradiction
    intro none_
    exact occupied fun x t ne row => (none_ ⟨x,t,ne,row⟩).elim
  obtain ⟨call,c',pending,seen',who,num⟩ := observedParentReply mi selected step
  cases Option.some.inj (seen'.symm.trans seen)
  have number : Engine.syscallNumber call.entry.context = 61 := BitVec.eq_of_toNat_eq (num.symm.trans nr)
  cases KernelFrame.reply mi step with
  | @syscall tid call' r pending' ran done_ _ _ _ _ _ _ _ _ _ _ _ _ stored =>
    obtain rfl := Option.some.inj (call'.selected.symm.trans selected)
    cases Option.some.inj (pending'.symm.trans pending)
    have ran61 : Syscalls.execute s.external 61 (Engine.syscallArguments call.entry.context) answers
        (Engine.cpuInfo P) = .ok r := number ▸ ran
    obtain ⟨frame,shape⟩ := waitPeerFrame mi selected present ran61
    apply peerFrameReply inv src selected noExec seen ⟨by omega,by omega,by omega,by omega⟩ call pending ran
      done_ stored frame shape (Sub.ChildExecPath.parent_wait_handler mi pk.bssValid call number ran).space
      (Contracts.Reply.wait_reply_events inv ran61 done_) step
    intro peer
    rw [outstandingChild_snoc]
    unfold childAfter
    rw [seen]
    dsimp only
    simp only [who,nr,ne_eq,not_true_eq_false,↓reduceIte]
    cases res : c.result with
    | none => rfl
    | some n =>
      cases tracked : outstandingChild h with
      | none => rfl
      | some tid =>
        simp only [ite_eq_right_iff,reduceCtorEq,imp_false]
        rintro ⟨-,arg,-⟩
        have alone := Sub.MTruncate.reply_wait_alone inv mi step seen who nr (by simp [res]) arg tracked
        obtain ⟨x,t,ne,row⟩ := present
        have gone := Sub.MTruncate.alone_task alone ne
        rw [peer x ne,row] at gone
        cases gone
  | exit _ cur hit ph | start cur hit ph =>
    obtain rfl := Option.some.inj (cur.symm.trans selected)
    have good := (src.machine.pid1.settled _ hit).phase
    rw [ph] at good
    exact good.elim

/-- R3. PID 1's `close` reply of slot 2, 5 or 7 (`SinkCloses.liveCloseFd`). No such slot names a
socket, so the reply emits nothing (`closeReplyFrame`), and the close keeps every row but PID 1's
descriptor table, the open descriptions and the pipes (`closeOutcomeKept`). The descriptions the
engine's table names and PID 1's sink reader in slot 4 stay held, so their rows, the engine's input
pipe (`stdinAtCurrent`) and the sink survive. `parkedErase` rebases a parked engine's witnesses to
the new open-description table, and `parkedFrame` carries the mode to the reply's kernel. -/
theorem parentCloseReply (safe : PrefixSafeSrc) : ParentReplyAt 3 := by
  intro h s w answers u es c inv src selected noExec occupied seen nr step
  have mi := src.machine
  obtain ⟨call,c',pending,seen',who,num⟩ := observedParentReply mi selected step
  cases Option.some.inj (seen'.symm.trans seen)
  have number : Engine.syscallNumber call.entry.context = 3 := BitVec.eq_of_toNat_eq (num.symm.trans nr)
  obtain ⟨x,tx,ne,rowx⟩ : ∃ x t, x ≠ pid1 ∧ s.external.task? x = some t := by
    apply Classical.byContradiction
    intro none_
    exact occupied fun x t ne row => (none_ ⟨x,t,ne,row⟩).elim
  have out : outstandingChild h = some x :=
    ((inv.endpoint.refined.lifetime.domain.task x
      (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some rowx))).resolve_left ne).symm
  have argsEq : c.args = Engine.syscallArguments call.entry.context := by
    obtain ⟨ref,refPending,refNumber,args,_⟩ :=
      Contracts.Attempt.call_reply (e := Edge.mk s (.reply answers) u es) rfl seen
    revert ref refPending refNumber args
    rw [who]
    intro ref refPending _ args
    cases Option.some.inj (refPending.symm.trans pending)
    exact args
  have fd : (c.args.arg1.setWidth 32).toNat ∈ [2,5,7] := by
    rw [argsEq]
    exact SinkCloses.liveCloseFd inv src out rowx call number
  obtain ⟨p,v,k,_,how,silent,sel,post,controls⟩ :=
    closeReplyFrame inv mi step seen who nr (fun f slot sid => slotNotSocket mi.fds.1 fd slot sid)
  have present : s.external.task? pid1 = some p.task := (Contracts.Attempt.ref_task p).1
  have cur : s.external.currentTask? = some p.task := by simp [KernelData.currentTask?, selected, present]
  have ready : KernelStop.ReleaseTables s.external :=
    ⟨src.extra.stop.files,src.extra.stop.ownership.1,src.extra.stop.ownership.2,src.machine.sockets,
      src.machine.pid1.noKvm⟩
  have kk := closeOutcomeKept ready cur how
  have peer (tid) (ne : tid ≠ pid1) : u.external.task? tid = s.external.task? tid := by
    rw [post,task?_setTask,ite_eq_right (Ne.symm ne)]
    simp only [KernelData.task?,kk.tasks]
  have uProc : u.external.processes = s.external.processes := by rw [post]; exact kk.processes
  have uSpaces : u.external.spaces = s.external.spaces := by rw [post]; exact kk.spaces
  have uFiles (id)
      (held : (s.external.modifyFileTable p.task.fileTable (·.erase (c.args.arg1.setWidth 32).toNat)).openFileHeld id = true) :
      u.external.openFiles.openFiles.get? id = s.external.openFiles.openFiles.get? id := by
    rw [post]; exact kk.held id held
  have uPipe (id f q)
      (held : (s.external.modifyFileTable p.task.fileTable (·.erase (c.args.arg1.setWidth 32).toNat)).openFileHeld id = true)
      (found : s.external.openFiles.openFiles.get? id = some f) (target : f.target = .pipe q) :
      u.external.pipe? q = s.external.pipe? q := by
    rw [post]; exact kk.pipes id f q held found target
  have away (tid) (ne : tid ≠ pid1) : u.external.current ≠ some tid := fun eq =>
    ne (Option.some.inj (sel.1.symm.trans eq)).symm
  obtain ⟨_,afterFacts⟩ := Fields.Procs.step_reply inv mi step
  apply pid1ReplyStep inv src selected noExec seen ⟨by omega,by omega,by omega,by omega⟩ silent peer
  · intro tid _
    simp only [KernelData.process?,uProc]
  · intro tid ne
    unfold childExecutable
    rw [peer tid ne]
    simp only [KernelData.space?,uSpaces]
  · rw [outstandingChild_snoc]
    unfold childAfter
    rw [seen]
    dsimp only
    simp only [who,nr,ne_eq,not_true_eq_false,↓reduceIte]
  · intro i q run joint b req weights loaded past solo rec cur' launch pre other old
    obtain rfl : x = run.tid := Option.some.inj (out.symm.trans cur'.2.1)
    obtain ⟨r4,at4,target4,status4⟩ :=
      sinkReaderAt inv src cur'.1 rec.attempt cur'.2.1 ⟨tx,rowx⟩ rec.channels.2.2
    have n4 : (c.args.arg1.setWidth 32).toNat ≠ 4 := by
      intro eq
      have mem := fd
      rw [eq] at mem
      simp at mem
    obtain ⟨id4,file4,held4⟩ := pid1HeldAfterClose present n4 at4
    have uSink : u.external.pipe? run.sink = s.external.pipe? run.sink := uPipe id4 r4 run.sink held4 file4 target4
    have reader4 : r4.Readable := by
      unfold OpenFile.Readable OpenFile.hasFlag
      rw [status4]
      decide
    have distinct : p.task.fileTable ≠ tx.fileTable :=
      Ne.symm (src.machine.childFds.own run.tid tx p.task other rowx present)
    have uSource (t) (found : s.external.task? run.tid = some t) (live : t.exitWork = none) :
        u.external.pipe? run.source = s.external.pipe? run.source := by
      obtain ⟨f0,at0,target0⟩ := stdinAtCurrent safe inv src rec cur' found live
      obtain ⟨id0,file0,held0⟩ := otherHeldAfterClose rowx distinct at0
      exact uPipe id0 f0 run.source held0 file0 target0
    have liveOf (t : Task) (ph : t.phase = .user ∨ ∃ ctx, t.phase = .parked ctx) : t.exitWork = none := by
      rcases ph with ph | ⟨_,ph⟩ <;> simp [Task.exitWork,ph]
    have uRows (t) (found : s.external.task? run.tid = some t) (live : t.exitWork = none) :
        FileRows run.tid run.source s u := by
      have table : u.external.fileTable? tx.fileTable = s.external.fileTable? tx.fileTable := by
        rw [post]; exact kk.tables _ distinct
      refine .ofHeld ?_ ?_ (uSource t found live)
      · rw [peer _ other,rowx,Option.bind_some,Option.bind_some,table]
      · intro t' tab fd' e found' tabAt slot
        cases Option.some.inj (found'.symm.trans rowx)
        exact uFiles e.openFileId (TwoProcessFrame.held_of_descriptor _
          ((TwoProcessFrame.erase_other_table _ _ _ _ distinct).trans tabAt) slot)
    refine replySource inv src rec cur' selected other old (peer _ other) (away _ other)
      afterFacts.noNotification uProc (by unfold Llama2c.pipeBytes; rw [uSink])
      (fun t found ph => by unfold Llama2c.pipeBytes; rw [uSource t found (liveOf t ph)])
      (fun t found live => ⟨uSink,?_⟩) uRows ?_
    · rw [hasReader ((uFiles id4 held4).trans file4) target4 reader4, hasReader file4 target4 reader4]
    · intro t ctx found pk sem
      have erased := parkedErase (F := u.external.openFiles) sem ⟨ctx,by rw [found]; simp [pk]⟩
        (fun t' tab found' tabAt fd' e slot => by
          cases Option.some.inj (found'.symm.trans rowx)
          exact uFiles e.openFileId (TwoProcessFrame.held_of_descriptor _
            ((TwoProcessFrame.erase_other_table _ _ _ _ distinct).trans tabAt)
            (by simpa only [Std.TreeMap.get?_eq_getElem?] using slot)))
      apply parkedFrame (A := {s with external := {s.external with openFiles := u.external.openFiles}})
        (fun tid ne => peer tid ne) uProc uSpaces (by rw [post]; exact kk.backing)
        (by rw [post]; exact kk.fsContexts) (by rw [post]; exact kk.fileSystem) rfl
        (fun t' found' => by
          cases Option.some.inj (found'.symm.trans rowx)
          rw [post]; exact kk.tables _ distinct)
        (uSource t found (liveOf t (.inr ⟨ctx,pk⟩))) uSink
        (fun template => (controls template).trans rfl) (by rw [post]; exact kk.hostFacts) other
        (show s.external.current ≠ some run.tid by
          rw [selected]; exact fun eq => other (Option.some.inj eq).symm)
        erased

/-- R4. The canonical premise, given the engine's prefix safety (`Engine.prefixSafe`). -/
theorem parentCloseSleepWait (safe : PrefixSafeSrc) : ParentCloseSleepWaitSrc := by
  intro h s w answers u es c inv src selected noExec occupied seen member step
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with nr | nr | nr
  · exact parentCloseReply safe inv src selected noExec occupied seen nr step
  · exact parentSleepReply inv src selected noExec occupied seen nr step
  · exact parentWaitReply inv src selected noExec occupied seen nr step

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
