import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteSeedBeforeFork
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SinkReader
import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecPipeWalk
import ProvableZdr.Gate.Proof.Machine.Extra.ChildDup
import ProvableZdr.Gate.Proof.Machine.Extra.DupChannels
import ProvableZdr.Gate.Contracts.Launch.Inputs
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! The pipe half of the seed window at the committed exec, source-locally: the input pipe
keeps its queued request and gains no writer from the fork to the exec, and PID 1 still
reads the output pipe after it. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedInput
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Extra.ChildTrack Sub.ChildExecPath Sub.ExecIsolation Sub.SealSite.ChildGate
open Quiet Quiet.Handlers Quiet.Handlers.Walk Sub.CatalogFrames Sub.KfFields
set_option maxRecDepth 8000

/-- What a step keeps of one pipe: its row stays or goes, and it gains no writer. -/
def InputKept (s u : KernelState) (id : PipeId) : Prop :=
  (∀ row, u.external.pipe? id = some row → s.external.pipe? id = some row) ∧
    (s.external.pipeHasWriter id = false → u.external.pipeHasWriter id = false)

theorem InputKept.refl (s : KernelState) (id : PipeId) : InputKept s s id :=
  ⟨fun _ found => found, fun closed => closed⟩

theorem InputKept.trans {a b c : KernelState} {id} (ab : InputKept a b id) (bc : InputKept b c id) :
    InputKept a c id :=
  ⟨fun row found => ab.1 row (bc.1 row found), fun closed => bc.2 (ab.2 closed)⟩

theorem InputKept.tables {s u : KernelState} {id} (pipes : u.external.pipes = s.external.pipes)
    (files : u.external.openFiles = s.external.openFiles) : InputKept s u id := by
  refine ⟨fun row found => by simpa only [KernelData.pipe?,pipes] using found,fun closed => ?_⟩
  simpa only [KernelData.pipeHasWriter,files] using closed

/-- No new writer when every pipe description after a handler was one before it. -/
theorem no_writer_back {s u : KernelState} {k : KernelData} {id : PipeId}
    (back : ∀ {i f pipe}, k.openFiles.openFiles.get? i = some f → f.target = .pipe pipe →
      s.external.openFiles.openFiles.get? i = some f)
    (files : FilesKept k u.external) (closed : s.external.pipeHasWriter id = false) :
    u.external.pipeHasWriter id = false := by
  cases late : u.external.pipeHasWriter id with
  | false => rfl
  | true =>
    obtain ⟨i,f,opened,kind,mode⟩ := ExecPipes.openFile_of_writer late
    obtain ⟨old,prior,status,target⟩ := files.opened i f opened
    have orig : old.target = .pipe id := by
      rw [kind] at target
      rcases target with same | ⟨_,_,bad,_⟩ | ⟨_,_,bad,_⟩ | ⟨_,_,bad,_⟩
      · exact same.symm
      all_goals cases bad
    have writable : old.Writable := by
      simpa only [OpenFile.Writable,OpenFile.hasFlag,status] using mode
    rw [ExecPipes.writer_of_openFile (back prior orig) orig writable] at closed
    contradiction

theorem subOfEq {k u : KernelData} (same : PipesEq k u) : SinkRelease.PipesSub k u :=
  fun _ _ found => by simpa only [KernelData.pipe?,show u.pipes = k.pipes from same] using found

private theorem dispatchSub {k nr raw answers cpu result} {handler : Handler}
    (which : catalog.lookup nr = some handler)
    (body : ∀ {last out}, (handler raw).run {kernel := k,answers := answers,cpu := cpu} = .ok (out,last) →
      SinkRelease.PipesSub k last.kernel)
    (done : Syscalls.execute k nr raw answers cpu = .ok result) : SinkRelease.PipesSub k result.kernel :=
  (SinkDispatch.dispatch (post := fun _ => True) which (fun ran => ⟨body ran,trivial⟩)
    (fun kept same _ => fun id p found => kept id p
      (by simpa only [KernelData.pipe?,show _ = _ from same] using found)) done).1

/-- The closed-handler numbers met in a setup window keep each pipe row or drop it. -/
def Listed (n : Nat) : Prop :=
  ((footprint n).pipes = false ∧ n ∉ pipesPending) ∨ n ∈ [3,62]

theorem handlerSub {s : KernelState} {nr : BitVec 64} {raw answers cpu result}
    (mi : MachineInv s) (covered : Listed nr.toNat)
    (done : Syscalls.execute s.external nr raw answers cpu = .ok result) :
    SinkRelease.PipesSub s.external result.kernel := by
  rcases covered with ⟨unchanged,regular⟩ | other
  · cases which : catalog.lookup nr with
    | none => unfold Syscalls.execute at done; rw [which] at done; cases done
    | some op =>
      apply dispatchSub which _ done
      exact fun ran => subOfEq (catalog_pipes nr op which regular raw ran unchanged)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at other
  rcases other with h|h
  · obtain rfl : nr = 3 := BitVec.eq_of_toNat_eq h
    apply dispatchSub (rfl : catalog.lookup 3 = some _) _ done
    intro last out ran
    obtain ⟨_,inner,_⟩ := ProvableZdr.Gate.Proof.Walk.returning_run ran
    exact SinkWalk.close_sub _ inner
  · obtain rfl : nr = 62 := BitVec.eq_of_toNat_eq h
    apply dispatchSub (rfl : catalog.lookup 62 = some _) _ done
    intro last out ran
    exact subOfEq (((privconst% ProvableZdr.Gate.Proof.Sub.KfFields.SinkMiscRows
      ProvableZdr.Gate.Proof.Sub.KfFields.SinkMiscRows.KillRow.raw_keeps) (k0 := s.external) _
      ⟨rfl,Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions⟩ ran).1)

private theorem pid1Numbers : ∀ n ∈ ([3,62,230,61] : List Nat), n ∈ closedReplyNumbers ∧ Listed n := by
  unfold Listed; decide +kernel

private theorem childNumbers : ∀ n ∈ ([33,117,119,302,59] : List Nat),
    (n ∈ closedReplyNumbers ∧ Listed n) ∨ n = 33 ∨ n = 59 := by
  unfold Listed; decide +kernel

/-- One step of the setup window keeps the input pipe's row and its lack of a writer. -/
private theorem inputStep {h s w d u es tid p j id}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (other : tid ≠ pid1)
    (index : outstandingChild h = some tid) (held : Holds rules tid p (.setup j) s)
    (inside : ¬ Outside s tid) (next : ¬ Outside u tid)
    (step : Engine.step P s d = .next u es) : InputKept s u id := by
  have actor {who t} (found : s.external.task? who = some t) : who = pid1 ∨ who = tid := by
    have dom := inv.endpoint.refined.lifetime.domain.task who
      (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))
    simpa only [index, Option.some.injEq] using dom
  obtain ⟨child, live⟩ : ∃ child, s.external.task? tid = some child := by
    cases row : s.external.task? tid with
    | some t => exact ⟨t,rfl⟩
    | none => exact (inside (fun _ found => by rw [row] at found; cases found)).elim
  have gate : childExecutable s tid ≠ some 4 := fun engine => inside (fun _ _ => .inl engine)
  cases d with
  | run x =>
    have resources := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.RunResources
      ProvableZdr.Gate.Proof.Extra.KernelStop.Resources.run) (KernelFrame.run src.machine step).edits
      (KernelStop.Resources.initial src.extra.stop src.extra.prefixRest.noStarting)
    exact .tables resources.pipes resources.files
  | schedule t =>
    have stored := (KernelFrame.schedule src.machine step).stored.fields
    have pipes := congrArg KernelData.pipes stored
    have files := congrArg KernelData.openFiles stored
    exact .tables pipes files
  | network sid packet =>
    have pipes : u.external.pipes = s.external.pipes :=
      congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.pipes)
        (EngineProjection.network_view step)
    have view := Pid1View.network step
    refine ⟨fun row found => by simpa only [KernelData.pipe?,pipes] using found,fun closed => ?_⟩
    cases after : u.external.pipeHasWriter id with
    | false => rfl
    | true =>
      obtain ⟨i,f,found,kind,mode⟩ := ExecPipes.openFile_of_writer after
      obtain ⟨file,prior,same⟩ := view.back i f found
      cases same.eq_of_after (fun _ bad => by rw [kind] at bad; cases bad)
      rw [ExecPipes.writer_of_openFile prior kind mode] at closed
      contradiction
  | trigger _ _ => exact (Pid1Phase.trigger inv src.machine step).elim
  | externalPipeEnd _ => external_pipe_end
  | reapExternal _ => exact (Pid1Phase.reapExternal inv src.machine step).elim
  | resume who answers =>
    obtain ⟨_,_,task,entry,wait,_,_,found,blocked,_⟩ := (KernelFrame.resume src.machine step).trace
    rcases actor found with rfl | rfl
    · rcases Sub.ChildReadEnds.ForkSlot.pid1ChildWaits inv src other live found blocked with
          ⟨sl,rfl⟩ | ⟨tg,a,v,rfl⟩ <;>
        exact (fun kept => InputKept.tables kept.1 kept.2) (Quiet.Retry.keptDescriptions step
          src.machine.pid1.noKvm
          (.inl (by simp [Quiet.edgeFootprint,found,Task.heldWait,blocked,Quiet.Footprint.kept])))
    · exact (setup_no_resume src.machine held gate step).elim
  | reply answers =>
    cases KernelFrame.reply src.machine step with
    | @syscall who call r pending ran done_ _ _ _ _ _ common _ _ _ _ _ _ stored _ exec _ after =>
      have same : u.external.pipes = r.kernel.pipes := (congrArg KernelData.pipes stored.fields :)
      have rows (sub : SinkRelease.PipesSub s.external r.kernel) :
          ∀ row, u.external.pipe? id = some row → s.external.pipe? id = some row :=
        fun row found => sub id row (by simpa only [KernelData.pipe?,same] using found)
      have closedRow (pair : (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers ∧
          Listed (Engine.syscallNumber call.entry.context).toNat) : InputKept s u id :=
        ⟨rows (handlerSub src.machine pair.2 ran),
          keeps_no_writer ((common pair.1).replied.files.trans after.child.files)⟩
      obtain ⟨cur,found,phase⟩ := pendingSyscall_lookup call
      rcases actor found with rfl | rfl
      · exact closedRow (pid1Numbers _ (parentPendingCalls inv src other live call))
      · have nums := setup_call_numbers src.machine other held gate call
        rcases childNumbers _ nums with pair | n33 | n59
        · exact closedRow pair
        · have nr : Engine.syscallNumber call.entry.context = 33 := BitVec.eq_of_toNat_eq n33
          obtain ⟨small,from_,to_,_,_⟩ := pending_dup_stage held call nr
          obtain ⟨_,_,err | ⟨_,placed⟩⟩ :=
            dup2_dispatch_result src.machine.pid1.noKvm src.machine.sockets small from_ to_ (nr ▸ ran)
          · obtain ⟨_,eq⟩ := err
            refine ⟨rows (fun i row found => by rw [eq] at found; exact found),
              keeps_no_writer ?_⟩
            rw [← eq]
            exact after.child.files
          · obtain ⟨tab,caller,d,_,_,_,change⟩ := placed
            rcases change with eq | ⟨rel,evs,released⟩
            · have pipesEq : r.kernel.pipes = s.external.pipes := by rw [eq]; rfl
              have filesEq : r.kernel.openFiles = s.external.openFiles := by rw [eq]; rfl
              exact ⟨rows (subOfEq pipesEq), keeps_no_writer
                ((FilesKept.of_eq filesEq (fun e => by rw [eq]; exact e)).trans after.child.files)⟩
            · have st : PipeStep (s.external.modifyFileTable caller.fileTable
                  (·.insert j ⟨d.entry.openFileId,false⟩)) r.kernel :=
                release_checked_pipe_step ⟨src.machine.pid1.noKvm.files,src.machine.pid1.noKvm.vms⟩
                  src.machine.sockets released
              refine ⟨rows ?_,no_writer_back (fun found target => st.back found target) after.child.files⟩
              intro i row found
              change r.kernel.pipes.get? i = some row at found
              change s.external.pipes.get? i = some row
              rcases st.queues i with eq | gone
              · rw [eq] at found; exact found
              · rw [gone] at found; cases found
        · have nr : Engine.syscallNumber call.entry.context = 59 := BitVec.eq_of_toNat_eq n59
          have stays : ∀ ip sp, r.outcome ≠ .executes ip sp := by
            intro ip sp outcome
            have hit : executed ⟨s,.reply answers,u,es⟩ who = true := by
              rw [nr] at ran
              have fixed : Syscalls.execute s.external (59#64) (Engine.syscallArguments call.entry.context)
                  answers (Engine.cpuInfo P) = .ok r := ran
              simp [executed,Id.run,cur,found,phase,pending,nr]
              rw [fixed]
              simp [outcome]; rfl
            exact next (fun t found => .inl (exec_outside_core inv src.machine step hit
              (fun ref pending number => execPathSrc ref inv src src.machine other pending number) t found))
          exact ⟨rows (subOfEq (ExecFail.exec_fail_pipes call src.machine nr ran stays)),
            keeps_no_writer ((exec nr).trans after.child.files)⟩
    | @exit who task work r cur found phase =>
      rcases actor found with rfl | rfl
      · obtain ⟨t,lookup,_,alive,_⟩ := src.machine.pid1.pid1Process.task
        cases Option.some.inj (found.symm.trans lookup)
        simp [Task.exitWork,phase] at alive
      · exact (inside (fun _ eq => by cases Option.some.inj (found.symm.trans eq); exact .inr ⟨work,phase⟩)).elim
    | start _ found phase => exact (src.extra.prefixRest.noStarting _ _ _ _ found phase).elim

/-- From fork through the last setup instruction, a pipe keeps its row and gains no writer. -/
theorem inputThroughSetup {h s w tid j pre f tail p id} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (other : tid ≠ pid1) (cut : h = pre ++ f :: tail)
    (live : ∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid)
    (walk : Walk rules tid p f.after tail (.setup j) s) (atEnd : ¬ Outside s tid) :
    InputKept f.after s id := by
  apply Or.resolve_left _ atEnd
  apply (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.LiveArchive ProvableZdr.Gate.Proof.Sub.ChildExecPath.along)
    (base := pre ++ [f]) walk ?_ (fun _ z => Outside z tid ∨ InputKept f.after z id)
    (.inr (InputKept.refl _ _))
  · intro hist w' v' k n e before facts after_ index held _ ran _ old
    by_cases outside : Outside e.after tid
    · exact .inl outside
    have inside : ¬ Outside e.before tid := fun gone => outside (outsideKept before facts other index ran gone)
    exact .inr ((old.resolve_left inside).trans (inputStep before facts other index held inside outside ran))
  · intro xs x rest split
    have split' : h = ((pre ++ [f]) ++ xs) ++ x :: rest := by simp [cut,split]
    obtain ⟨⟨v,inv'⟩,src'⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src split'
    have index := live xs.length (by simp [split])
    exact ⟨v,inv',src',by simpa [split] using index,Contracts.Reply.after_edge inv split'⟩

open scoped LinuxUserProofs.VM.FileTableOrder in
set_option maxHeartbeats 800000 in
/-- Copy (`Src.sinkRowAcrossExec`, any descriptor and pipe): a pipe that the child still names
after the commit keeps its row across close-on-exec and the release of the old table. -/
theorem pipeRowAcrossExec {s u : KernelState} {answers : List Answer} {es : List Event} {tid : Tid}
    {p : AttemptChannels} (mi : MachineInv s) (held : Holds rules tid p (.setup 3) s)
    (hit : executed ⟨s,.reply answers,u,es⟩ tid = true) (step : Engine.step P s (.reply answers) = .next u es)
    {n : Nat} {f : OpenFile} {id : PipeId} (fd : descriptorFile? u tid n = some f)
    (target : f.target = .pipe id) : u.external.pipe? id = s.external.pipe? id := by
  obtain ⟨ref, _, _, _, _⟩ := pending_at_exec mi hit
  obtain ⟨_, found, _⟩ := pendingSyscall_lookup ref
  obtain ⟨call, r, ip, sp, pending, nr, run, out, done_⟩ :=
    KernelFrame.executed_handler mi step hit found
  obtain ⟨_, found, _⟩ := pendingSyscall_lookup call
  obtain ⟨v, ⟨kPipes, kOpen, kTables⟩, same, holds⟩ := exec_read mi call nr run out
    (S := fun k => k.pipes = s.external.pipes ∧ k.openFiles = s.external.openFiles ∧
      k.fileTables = s.external.fileTables)
    ⟨rfl, rfl, rfl⟩ (fun held _ _ => by unfold StackGrowth.grow; split <;> exact held)
  have bPipes : v.built.pipes = s.external.pipes := holds.builtPipes.trans (holds.midPipes.trans kPipes)
  have mTables : v.mid.fileTables = s.external.fileTables := holds.midTables.trans kTables
  have result := KernelFrame.childExecveFilesFilters mi call nr run
  have after := KernelFrame.completion result.1.1.ready result.2 done_
  have opened : u.external.openFiles = r.kernel.openFiles := after.rows.opened
  have pipes := congrArg KernelData.pipes (after.stored result.1.1.rseq).fields
  change u.external.pipes = r.kernel.pipes at pipes
  have saved := (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs
    ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  obtain ⟨setup, _, _, _, _⟩ := held.2 _ saved
  obtain ⟨task, tab, _, _, _, _, _, _, foundTask, table, _⟩ :=
    setup
  obtain ⟨made, tables⟩ := holds.builtTables
  have freshRow : v.built.fileTable? v.fresh.fileTable = some made := by
    simp only [KernelData.fileTable?, tables, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert_self]
  have other : v.fresh.fileTable ≠ (Rseq.scheduleRefresh v.task).fileTable := by
    rw [same]
    cases Option.some.inj (found.symm.trans foundTask)
    intro eq'
    have eq : v.fresh.fileTable = call.task.fileTable := eq'
    have below := Execs.table_below_fold v.mid call.task.fileTable tab
      (by simpa only [KernelData.fileTable?, mTables] using table)
    have fresh := holds.freshTable
    rw [← eq, fresh] at below
    omega
  have kept := release_pipes holds.free holds.sockets freshRow other holds.released
  unfold descriptorFile? at fd
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at fd
  obtain ⟨_,_,_,_,entry,_,file⟩ := fd
  rw [opened] at file
  have row := kept.live file (pipe := id) target
  change u.external.pipes.get? id = s.external.pipes.get? id
  rw [pipes,row,bPipes]

open scoped LinuxUserProofs.VM.FileTableOrder in
set_option maxHeartbeats 800000 in
/-- Copy (`Sub.ExecIsolation.exec_pipe_contents`, reader part): the exec edge keeps a readable
description PID 1 holds, an open description on the pipe (`LinuxLemmas.Pipe.modeledPipeReader`). -/
theorem readerAcrossExec {s u : KernelState} {answers : List Syscalls.Answer} {es : List Event}
    {tid : Tid} (mi : MachineInv s) (hit : executed ⟨s, .reply answers, u, es⟩ tid = true)
    (step : Engine.step P s (.reply answers) = .next u es) {n : Nat} {file : OpenFile} {pipe : PipeId}
    (readsFile : descriptorFile? s pid1 n = some file) (target : file.target = .pipe pipe)
    (readable : file.Readable) : LinuxLemmas.Pipe.modeledPipeReader u.external pipe = true := by
  obtain ⟨ref, _, _, child, _⟩ := pending_at_exec mi hit
  obtain ⟨_, found, _⟩ := pendingSyscall_lookup ref
  obtain ⟨call, r, ip, sp, pending, nr, run, out, done_⟩ :=
    KernelFrame.executed_handler mi step hit found
  obtain ⟨_, found, _⟩ := pendingSyscall_lookup call
  obtain ⟨v, ⟨kPipes, kOpen, kTables⟩, same, holds⟩ := exec_read mi call nr run out
    (S := fun k => k.pipes = s.external.pipes ∧ k.openFiles = s.external.openFiles ∧
      k.fileTables = s.external.fileTables)
    ⟨rfl, rfl, rfl⟩ (fun held _ _ => by unfold StackGrowth.grow; split <;> exact held)
  have bOpen : v.built.openFiles = s.external.openFiles :=
    holds.builtOpen.trans (holds.midOpen.trans kOpen)
  have mTables : v.mid.fileTables = s.external.fileTables := holds.midTables.trans kTables
  have result := KernelFrame.childExecveFilesFilters mi call nr run
  have after := KernelFrame.completion result.1.1.ready result.2 done_
  have opened : u.external.openFiles = r.kernel.openFiles := after.rows.opened
  unfold LinuxUserPrelude.descriptorFile? at readsFile
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at readsFile
  obtain ⟨init, initFound, ptable, ptab, entry, slot, fileAt⟩ := readsFile
  have builtRow : v.built.fileTable? init.fileTable = some ptable := by
    obtain ⟨made, tables⟩ := holds.builtTables
    have below := Execs.table_below_fold v.mid init.fileTable ptable
      (by simpa only [KernelData.fileTable?, mTables] using ptab)
    have fresh := holds.freshTable
    have apart : compare v.fresh.fileTable init.fileTable ≠ .eq := by
      intro eq
      have := congrArg FileTableId.val (Std.LawfulEqCmp.eq_of_compare eq)
      omega
    have := ptab
    simp only [KernelData.fileTable?, tables, mTables, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert] at this ⊢
    rw [ite_eq_right apart]
    exact this
  have other : init.fileTable ≠ (Rseq.scheduleRefresh v.task).fileTable := by
    rw [same]
    exact fun eq => mi.childFds.own tid call.task init child found initFound eq.symm
  have kept := release_pipes holds.free holds.sockets builtRow other holds.released
  have left := kept.held slot (by rw [bOpen]; exact fileAt) target
  exact ExecPipes.modeledReader_of_openFile (state := u) (by rw [opened]; exact left) target readable

/-- The source already has PID 1's read end of the output pipe as its descriptor 4. -/
theorem pid1ReadsAtSource {h s w i q tid sink} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : (monAt installed h).active = some i) (record : (monAt installed h).attempts[i]? = some q)
    (pipe : q.pipes[1]? = some sink) (outstanding : outstandingChild h = some tid)
    (alive : ∃ t, s.external.task? tid = some t) :
    ∃ file, descriptorFile? s pid1 4 = some file ∧ file.target = .pipe sink ∧ file.status = 0 := by
  have window := Sub.ChildAssembly.aliveWindowPrefixWithBirth (suffix := []) (by simp) src
    (by rw [List.append_nil]; exact inv) active record outstanding alive
  simp only [List.append_nil] at window
  obtain ⟨_,_,_,⟨p,birth,output⟩,first,_,_,_,_,_,_,later⟩ := window
  have sources {n : Nat} {e : Edge} (pos : h[n]? = some e) : SourceFacts (h.take n) e.before := by
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp pos
    have split := (List.take_append_drop n h).symm
    rw [List.drop_eq_getElem_cons lt,eq] at split
    exact Sub.Pid1FdSources.src_at src split
  have row := SinkCarry.readerAtEnd inv sources first birth
    (fun lo pos => ⟨(later lo pos).1,(later lo pos).2.1⟩)
  obtain ⟨r,slot,target,status⟩ := row
  obtain ⟨f,at4,st,kind⟩ := (Sub.Pid1Table.ledgerAgrees_of_history inv src.prefixMachine).held 4 r slot
  cases Option.some.inj (pipe.symm.trans output)
  exact ⟨f,at4,(kind.eq ⟨by rw [target]; nofun,by rw [target]; nofun,by rw [target]; nofun⟩).trans target,
    st.trans status⟩

/-- The input pipe's queue and writers, and PID 1's read end of the output pipe, after the
committed exec of the child born at `f`. -/
theorem inputAtExec {h s w u es answers tid pre f tail p i q}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (hit : executed ⟨s,.reply answers,u,es⟩ tid = true) (cut : h = pre ++ f :: tail)
    (birth : Birth pre f tid p)
    (live : ∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid)
    (walk : Walk rules tid p f.after tail (.setup 3) s)
    (stdin : descriptorFile? u tid 0 = some (Llama2c.pipeFile p.input 0))
    (active : (monAt installed h).active = some i) (record : (monAt installed h).attempts[i]? = some q)
    (output : q.pipes[1]? = some p.output) :
    u.external.pipeHasWriter p.input = false ∧
      Llama2c.pipeBytes u p.input = (lines p.request).toList ∧
      LinuxLemmas.Pipe.modeledPipeReader u.external p.output = true := by
  obtain ⟨call,_,nr,other,_⟩ := pending_at_exec src.machine hit
  have kept := inputThroughSetup (id := p.input) inv src other cut live walk
    (OutsideFrame.pending_inside src.machine other call nr)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,closed0,_,filled0,_,_⟩ := birth
  -- presence at the source, from the child's descriptor 0 at setup 3
  have saved := (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs
    ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  obtain ⟨_,_,_,input,_⟩ := walk.last.2 _ saved
  change descriptorFile? s tid 0 = _ at input
  unfold descriptorFile? at input
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at input
  obtain ⟨_,_,_,_,entry,_,file⟩ := input
  have present : (s.external.pipe? p.input).isSome = true := src.extra.stop.files entry.openFileId _ file
  obtain ⟨row,atRow⟩ := Option.isSome_iff_exists.mp present
  have atFork := kept.1 row atRow
  have across := pipeRowAcrossExec src.machine walk.last hit step stdin rfl
  have outstanding : outstandingChild h = some tid := by
    have last := live tail.length (Nat.le_refl _)
    rw [cut]
    simpa using last
  obtain ⟨_,found,_⟩ := pendingSyscall_lookup call
  obtain ⟨file4,at4,target4,status4⟩ :=
    pid1ReadsAtSource inv src active record output outstanding ⟨_,found⟩
  refine ⟨exec_keeps_no_writer src.machine hit step (kept.2 closed0),?_,
    readerAcrossExec src.machine hit step at4 target4 (by
      unfold OpenFile.Readable OpenFile.hasFlag; rw [status4]; decide)⟩
  rw [← filled0]
  unfold Llama2c.pipeBytes
  rw [across,atRow,atFork]

/-- Copy (`Src.window_attempt_len`, both pipe ends): along the setup window of an outstanding
child, the monitor's active attempt is the fork's, with the fork's child and its input and output
pipes. -/
theorem trackedPipesWindow {pre : List Edge} {fork : Edge} {tid : Tid} {p : AttemptChannels}
    (birth : Birth pre fork tid p) :
    ∀ (n : Nat) (past : List Edge), past.length = n → ∀ {s : KernelState} {w : Cursor},
      Invariant installed ((pre ++ [fork]) ++ past) s w →
      (∀ i ≤ past.length, outstandingChild ((pre ++ [fork]) ++ past.take i) = some tid) →
      ∃ q, Sub.Pid1OpenSites.Launch.Active ((pre ++ [fork]) ++ past) p.attempt q ∧ q.child = some tid ∧
        q.pipes[0]? = some p.input ∧ q.pipes[1]? = some p.output := by
  intro n
  induction n with
  | zero =>
    intro past len s w _ _
    have empty : past = [] := List.eq_nil_of_length_eq_zero len
    subst empty
    obtain ⟨q, active, record, child, input, output, _⟩ := birth.2.2.2.2.1
    exact ⟨q, ⟨by simpa using active, by simpa using record⟩, child, input, output⟩
  | succ n ihn =>
    intro whole_past len s w inv current
    have ne : whole_past ≠ [] := by
      intro empty
      rw [empty] at len
      cases len
    obtain ⟨past, x, rfl⟩ : ∃ past x, whole_past = past ++ [x] :=
      ⟨_, _, (List.dropLast_concat_getLast ne).symm⟩
    have lenPast : past.length = n := by simp at len; omega
    let h0 := (pre ++ [fork]) ++ past
    have whole : (pre ++ [fork]) ++ (past ++ [x]) = h0 ++ [x] := by simp [h0]
    rw [whole] at inv ⊢
    obtain ⟨v, invBefore⟩ : ∃ v, Invariant installed h0 x.before v := by
      obtain ⟨v, cut⟩ := inv.prefix h0.length x (by simp)
      rw [List.take_left] at cut
      exact ⟨v, cut⟩
    have prior : ∀ i ≤ past.length, outstandingChild ((pre ++ [fork]) ++ past.take i) = some tid :=
      fun i bound => by
        have at_ := current i (by simp; omega)
        rw [List.take_append_of_le_length (by omega)] at at_
        exact at_
    obtain ⟨q, ⟨active, record⟩, child, input, output⟩ := ihn past lenPast invBefore prior
    have hk : (h0 ++ [x])[h0.length]? = some x := by simp
    have evo := (privconst% ProvableZdr.Gate.Proof.Launch.AttemptStepHistory
      ProvableZdr.Gate.Proof.Launch.stepEvo_at) installed (h0 ++ [x]) inv.endpoint.monitor
      (fun k bound => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt bound)) hk
    have succ := (privconst% ProvableZdr.Gate.Proof.Launch.AttemptStepHistory
      ProvableZdr.Gate.Proof.Launch.monAt_take_succ) installed (h0 ++ [x]) hk
    rw [List.take_left] at evo succ
    have full : (h0 ++ [x]).take (h0.length + 1) = h0 ++ [x] :=
      List.take_of_length_le (by simp)
    rw [full] at succ
    obtain ⟨q', record', _, _, keep, _, _, _, _, _, pipes⟩ := evo.active_evo p.attempt q active record
    have child' : q'.child = some tid := (keep (by simp [child])).trans child
    have pipes' : q'.pipes = q.pipes := by
      rcases pipes with same | ⟨none, _⟩
      · exact same
      · rw [child] at none
        cases none
    have outstanding := current (past.length + 1) (by simp)
    rw [List.take_of_length_le (by simp), whole] at outstanding
    obtain ⟨j, qj, ⟨activeJ, recordJ⟩, childJ, _⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteSeedWindow
      ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.active_of_outstanding) inv.endpoint.monitor outstanding
    rw [succ] at activeJ recordJ
    have same : j = p.attempt := by
      rcases evo.active_new j activeJ with was | fresh
      · exact Option.some.inj (was.symm.trans active)
      · have pushedJ := (evo.pushed j qj fresh recordJ).2.1
        rw [childJ] at pushedJ
        cases pushedJ
    subst same
    refine ⟨q', ⟨?_, ?_⟩, child', ?_, ?_⟩
    · rw [succ]
      exact activeJ
    · rw [succ]
      exact record'
    · rw [pipes']
      exact input
    · rw [pipes']
      exact output

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedInput
