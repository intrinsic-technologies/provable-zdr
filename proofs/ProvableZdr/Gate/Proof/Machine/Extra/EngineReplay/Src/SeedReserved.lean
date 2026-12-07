import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedReservedExec
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedInput
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ParentReply
import ProvableZdr.Gate.Proof.Machine.Extra.ForkBirth
import ProvableZdr.Gate.Proof.Machine.ProcessKill
import ProvableZdr.Gate.Proof.Machine.ProcessTaskCalls
import ProvableZdr.Gate.Proof.Machine.ProcessExec
import ProvableZdr.Gate.Proof.Machine.KernelFrame.LimitChange
import ProvableZdr.Gate.Contracts.Launch.ForkCallOrigin
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # The child's table reserves no slot at its accepted exec

`noReserved` proves `Src.SeedNoReserved` source-locally:

* at the fork (`clearAtFork`), the child's table is `FileTable.copy` of PID 1's, which clears
  `reserved` (`ForkCopies.tables`, from the source facts at the cut);
* along the setup window (`clearStep`, carried by `LiveArchive.along` as in
  `SeedInput.inputThroughSetup`), the child keeps its table and no step adds a reserved slot to
  any table: the instruction, schedule, network and retry steps keep every table; PID 1's calls
  (3, 62, 230, 61) erase a descriptor or keep the tables; the child's calls (33, 117, 119, 302)
  install a descriptor or keep the tables, and a refused `execve` (59) keeps them;
* the committed `execve` installs `closeOnExec` of the child's table (`SeedReserved.exec_clear`).
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedReserved
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Extra.ChildTrack Sub.ChildExecPath Sub.ExecIsolation Sub.SealSite.ChildGate
open Files.WriteActions (KernelKeeps)
set_option maxRecDepth 8000

/-! ## The relations -/

/-- Every table that reserves no slot still reserves none. -/
def Keeps (k u : KernelData) : Prop := ∀ T, ClearAt k T → ClearAt u T

/-- Task `tid`'s row keeps its descriptor table. -/
def RowKept (k u : KernelData) (tid : Tid) : Prop :=
  ∀ t', u.task? tid = some t' → ∃ t, k.task? tid = some t ∧ t'.fileTable = t.fileTable

namespace Keeps

theorem refl (k : KernelData) : Keeps k k := fun _ h => h

theorem trans {a b c : KernelData} (ab : Keeps a b) (bc : Keeps b c) : Keeps a c :=
  fun T h => bc T (ab T h)

theorem of_tables {k u : KernelData} (same : u.fileTables = k.fileTables) : Keeps k u :=
  fun _ old => old.of_tables same

open scoped LinuxUserProofs.VM.FileTableOrder in
/-- An edit of one table that keeps its reserved slots. -/
theorem modify (k : KernelData) (T' : FileTableId) (f : FileTable → FileTable)
    (kept : ∀ t, (f t).reserved = t.reserved) : Keeps k (k.modifyFileTable T' f) := by
  intro T old table found n
  simp only [KernelData.fileTable?, KernelData.modifyFileTable, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_modify] at found
  split at found
  · rename_i eq
    obtain rfl : T' = T := Std.LawfulEqCmp.eq_of_compare eq
    obtain ⟨before, was, rfl⟩ := Option.map_eq_some_iff.mp found
    rw [kept]
    exact old before (by simpa only [KernelData.fileTable?, Std.TreeMap.get?_eq_getElem?] using was) n
  · exact old table (by simpa only [KernelData.fileTable?, Std.TreeMap.get?_eq_getElem?] using found) n

end Keeps

namespace RowKept

theorem refl (k : KernelData) (tid : Tid) : RowKept k k tid := fun t found => ⟨t, found, rfl⟩

theorem trans {a b c : KernelData} {tid : Tid} (ab : RowKept a b tid) (bc : RowKept b c tid) :
    RowKept a c tid := by
  intro t found
  obtain ⟨m, was, e1⟩ := bc t found
  obtain ⟨o, first, e2⟩ := ab m was
  exact ⟨o, first, e1.trans e2⟩

theorem of_tasks {k u : KernelData} {tid : Tid} (same : u.tasks = k.tasks) : RowKept k u tid :=
  fun t found => ⟨t, by simpa only [KernelData.task?, same] using found, rfl⟩

theorem of_childKept {k u : KernelData} {tid : Tid} (kept : ChildKept k u) : RowKept k u tid := by
  intro t found
  obtain ⟨old, was, keeps⟩ := kept.tasks tid t found
  exact ⟨old, was, keeps.2.1⟩

theorem of_replied {k u : KernelData} {tid : Tid} (kept : ChildReplied k u) : RowKept k u tid := by
  intro t found
  obtain ⟨old, was, _, table, _⟩ := kept.tasks tid t found
  exact ⟨old, was, table⟩

end RowKept

theorem Clear.step {k u : KernelData} {tid : Tid} (old : Clear k tid) (row : RowKept k u tid)
    (keeps : Keeps k u) : Clear u tid := by
  intro t' found
  obtain ⟨t, was, same⟩ := row t' found
  rw [same]
  exact keeps _ (old t was)

/-! ## Frames -/

private theorem storedTables {k u : KernelData} (f : KernelFrame.Stored k u) : u.fileTables = k.fileTables :=
  (congrArg KernelData.fileTables f.fields : (KernelFrame.storage u).fileTables = (KernelFrame.storage k).fileTables)

/-- Copy (`Pid1Prov.runPipes`, the descriptor tables): an instruction step keeps every table. -/
private theorem run_tables {k u : KernelData} (edits : KernelFrame.RunEdits k u) :
    u.fileTables = k.fileTables := by
  induction edits with
  | generated frame =>
    obtain ⟨_,eq | ⟨_,_,_,_,_,_,eq⟩⟩ := frame.changes <;> rw [eq] <;> rfl
  | repair repaired =>
    unfold Attempt.repairWrite? at repaired
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at repaired
    obtain ⟨_,_,_,_,_,_,_,_,mid,copy,rfl⟩ := repaired
    unfold KernelData.copyFilePage at copy
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copy
    obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copy
    rfl
  | growth grow =>
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := growStack?_eq_some grow
    unfold StackGrowth.grow
    split <;> rfl
  | syscall => rfl
  | groupExit => exact storedTables (KernelFrame.Stored.groupExit ..)
  | trans _ _ a b => exact b.trans a

private theorem quietClose {k mid u : KernelData} (old : Keeps k mid) (quiet : Quiet mid u) : Keeps k u :=
  old.trans (.of_tables quiet.tables)

private theorem memTables {a b : KernelData} (frame : Procs.MemoryFrame a b) : b.fileTables = a.fileTables := by
  cases frame; rfl

private theorem taskTables {k0 : KernelData} (f : Task → Task) :
    KernelKeeps (fun g => g.fileTables = k0.fileTables) (modifyCurrentTask f) := by
  intro c last v h ran
  obtain ⟨_,_,_,_,eq⟩ := run_modifyCurrentTask ran
  rw [eq]
  exact h

private theorem growingTables {k0 : KernelData} {α : Type} {op : SysM α}
    (body : KernelKeeps (fun g => g.fileTables = k0.fileTables) op) :
    KernelKeeps (fun g => g.fileTables = k0.fileTables) (growingStacks op) := by
  intro c last v old ran
  refine Installs.retry_fields (P := fun g => g.fileTables = k0.fileTables)
    (Q := fun g => g.fileTables = k0.fileTables) (fun g _ _ _ _ _ h => ?_) body old ran
  unfold StackGrowth.grow
  split <;> exact h

private theorem wake_tables (k : KernelData) (g : ProcessId) (t : Tid) (sig : Nat) :
    (k.wakeForSignal g t sig).1.fileTables = k.fileTables := by
  unfold KernelData.wakeForSignal
  dsimp only [Id.run, pure, bind]
  repeat' first | rfl | split

private theorem kill_keeps {k u : KernelData} {group tid}
    (changed : Contracts.Sink.ChildKillEffect k group tid u) : Keeps k u := by
  cases changed with
  | unchanged => exact .refl _
  | queued => exact .of_tables (wake_tables k group tid Signal.SIGKILL)
  | committed => exact .of_tables (wake_tables k group tid Signal.SIGKILL)

private theorem pid1Closed : ∀ n ∈ ([3,62,230,61] : List Nat), n ∈ closedReplyNumbers := by decide +kernel

private theorem childClosed : ∀ n ∈ ([117,119,302] : List Nat), n ∈ closedReplyNumbers := by decide +kernel

/-! ## One step of the setup window -/

set_option maxHeartbeats 1600000 in
/-- One step of the setup window keeps the child's table and adds no reserved slot to any table. -/
private theorem clearStep {h s w d u es tid p j}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (other : tid ≠ pid1)
    (index : outstandingChild h = some tid) (held : Holds rules tid p (.setup j) s)
    (inside : ¬ Outside s tid) (next : ¬ Outside u tid)
    (step : Engine.step P s d = .next u es) : RowKept s.external u.external tid ∧ Keeps s.external u.external := by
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
    have frame := KernelFrame.run src.machine step
    refine ⟨?_, .of_tables (run_tables frame.edits)⟩
    rcases frame.tasks with kept | ⟨who, mid, caller, entry, _, kept, found, eq⟩
    · exact .of_childKept kept
    · rw [eq]
      refine (RowKept.of_childKept kept).trans ?_
      intro t row
      rw [LinuxUserProofs.task?_setTask] at row
      split at row
      · rename_i same
        subst same
        cases row
        exact ⟨caller, found, rfl⟩
      · exact ⟨t, row, rfl⟩
  | schedule t =>
    have frame := KernelFrame.schedule src.machine step
    exact ⟨.of_childKept frame.tasks, .of_tables (storedTables frame.stored)⟩
  | network sid packet =>
    have view := EngineProjection.network_view step
    have tasks : u.external.tasks = s.external.tasks :=
      congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.tasks) view
    have tables : u.external.fileTables = s.external.fileTables :=
      congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.fileTables) view
    exact ⟨.of_tasks tasks, .of_tables tables⟩
  | trigger _ _ => exact (Pid1Phase.trigger inv src.machine step).elim
  | externalPipeEnd _ => external_pipe_end
  | reapExternal _ => exact (Pid1Phase.reapExternal inv src.machine step).elim
  | resume who answers =>
    have frame := KernelFrame.resume src.machine step
    obtain ⟨_,_,task,entry,wait,_,_,found,blocked,history,_⟩ := frame.trace
    rcases actor found with rfl | rfl
    · refine ⟨?_, .of_tables frame.passive.tables⟩
      intro t row
      obtain ⟨prev, before, kept⟩ := history.others tid t other row
      exact ⟨prev, before, kept.2.1⟩
    · exact (setup_no_resume src.machine held gate step).elim
  | reply answers =>
    cases KernelFrame.reply src.machine step with
    | @syscall who call r pending ran done_ _ _ _ noRestore _ common _ _ _ _ _ _ stored _ exec _ after =>
      have tail : RowKept r.kernel u.external tid ∧ Keeps r.kernel u.external :=
        ⟨.of_childKept after.child, .of_tables (storedTables stored)⟩
      suffices hand : RowKept s.external r.kernel tid ∧ Keeps s.external r.kernel from
        ⟨hand.1.trans tail.1, hand.2.trans tail.2⟩
      obtain ⟨cur,found,phase⟩ := pendingSyscall_lookup call
      rcases actor found with rfl | rfl
      · have num := parentPendingCalls inv src other live call
        refine ⟨.of_replied (common (pid1Closed _ num)).replied, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at num
        rcases num with n | n | n | n
        · have nr : Engine.syscallNumber call.entry.context = 3 := BitVec.eq_of_toNat_eq n
          rw [nr] at ran
          refine (ProvableZdr.Gate.Proof.Walk.dispatch_rel (R := Keeps s.external) (post := fun _ => True)
            (handler := Handler.returning fun raw =>
              LinuxUser.Syscalls.Files.Close.execute (LinuxUser.Syscalls.Files.Close.Arguments.decode raw))
            rfl (fun body => ?_) quietClose ran).1
          obtain ⟨v, inner, _⟩ := ProvableZdr.Gate.Proof.Walk.returning_run body
          rcases ProvableZdr.Gate.Proof.Files.close_run_release _ inner with same | ⟨table, fd, file, events, released⟩
          · rw [same]; exact ⟨.refl _, trivial⟩
          · refine ⟨Keeps.trans ?_ (.of_tables
              (Quiet.releaseChecked (by exact fun id sock hit => src.machine.sockets id sock hit) released).tables),
              trivial⟩
            exact Keeps.modify _ table (·.erase fd) (fun _ => rfl)
        · have nr : Engine.syscallNumber call.entry.context = 62 := BitVec.eq_of_toNat_eq n
          rw [nr] at ran
          exact (ProvableZdr.Gate.Proof.Walk.dispatch_rel (R := Keeps s.external) (post := fun _ => True)
            (handler := Kill.execute) rfl (fun body => by
              obtain ⟨_,_,effect⟩ := Procs.KillCall.handlerEffect inv call nr body
              exact ⟨kill_keeps effect, trivial⟩) quietClose ran).1
        · have nr : Engine.syscallNumber call.entry.context = 230 := BitVec.eq_of_toNat_eq n
          rw [nr] at ran
          exact .of_tables (PeerFrame.tables (sleepPeerFrame src.machine call ran).1
            (KernelFrame.Stored.refl _)).2.2.1
        · have nr : Engine.syscallNumber call.entry.context = 61 := BitVec.eq_of_toNat_eq n
          rw [nr] at ran
          exact .of_tables (PeerFrame.tables (waitPeerFrame src.machine cur ⟨tid, child, other, live⟩ ran).1
            (KernelFrame.Stored.refl _)).2.2.1
      · have nums := setup_call_numbers src.machine other held gate call
        simp only [List.mem_cons, List.not_mem_nil, or_false] at nums
        rcases nums with n | n | n | n | n
        · -- `dup2` (33): an entry is installed, and the displaced description may be released.
          have nr : Engine.syscallNumber call.entry.context = 33 := BitVec.eq_of_toNat_eq n
          obtain ⟨small,from_,to_,_,_⟩ := pending_dup_stage held call nr
          obtain ⟨_,_,err | ⟨_,placed⟩⟩ :=
            dup2_dispatch_result src.machine.pid1.noKvm src.machine.sockets small from_ to_ (nr ▸ ran)
          · obtain ⟨_,eq⟩ := err
            rw [eq]
            exact ⟨.refl _ _, .refl _⟩
          · obtain ⟨tab,caller,d,_,_,_,change⟩ := placed
            rcases change with eq | ⟨rel,evs,released⟩
            · rw [eq]
              exact ⟨.of_tasks rfl, .modify _ _ _ (fun _ => rfl)⟩
            · have quiet := Quiet.releaseChecked (by exact fun id sock hit => src.machine.sockets id sock hit) released
              refine ⟨.of_tasks quiet.tasks, Keeps.trans ?_ (.of_tables quiet.tables)⟩
              exact .modify _ _ _ (fun _ => rfl)
        · -- `setresuid` (117)
          have nr : Engine.syscallNumber call.entry.context = 117 := BitVec.eq_of_toNat_eq n
          refine ⟨.of_replied (common (childClosed _ (by rw [n]; decide))).replied, ?_⟩
          rw [nr] at ran
          refine (ProvableZdr.Gate.Proof.Walk.dispatch_rel (R := Keeps s.external) (post := fun _ => True)
            (handler := Handler.returning (Setresid.execute .user)) rfl (fun body => ?_) quietClose ran).1
          obtain ⟨_, inner, _⟩ := ProvableZdr.Gate.Proof.Walk.returning_run body
          exact ⟨.of_tables (Procs.setresid_preserves (S := fun g => g.fileTables = s.external.fileTables)
            .user _ (fun f => taskTables (fun t => {t with credentials := f t})) rfl inner), trivial⟩
        · -- `setresgid` (119)
          have nr : Engine.syscallNumber call.entry.context = 119 := BitVec.eq_of_toNat_eq n
          refine ⟨.of_replied (common (childClosed _ (by rw [n]; decide))).replied, ?_⟩
          rw [nr] at ran
          refine (ProvableZdr.Gate.Proof.Walk.dispatch_rel (R := Keeps s.external) (post := fun _ => True)
            (handler := Handler.returning (Setresid.execute .group)) rfl (fun body => ?_) quietClose ran).1
          obtain ⟨_, inner, _⟩ := ProvableZdr.Gate.Proof.Walk.returning_run body
          exact ⟨.of_tables (Procs.setresid_preserves (S := fun g => g.fileTables = s.external.fileTables)
            .group _ (fun f => taskTables (fun t => {t with credentials := f t})) rfl inner), trivial⟩
        · -- `prlimit64` (302)
          have nr : Engine.syscallNumber call.entry.context = 302 := BitVec.eq_of_toNat_eq n
          refine ⟨.of_replied (common (childClosed _ (by rw [n]; decide))).replied, ?_⟩
          rw [nr] at ran
          refine (ProvableZdr.Gate.Proof.Walk.dispatch_rel (R := Keeps s.external) (post := fun _ => True)
            (handler := Handler.returning fun a => growingStacks (Prlimit64.execute (.decode a)))
            rfl (fun body => ?_) quietClose ran).1
          obtain ⟨_, inner, _⟩ := ProvableZdr.Gate.Proof.Walk.returning_run body
          exact ⟨.of_tables (growingTables (KernelFrame.prlimit_body
            (Φ := fun g => g.fileTables = s.external.fileTables)
            (fun copied prior => (memTables (.copy copied)).trans prior) (fun _ _ _ _ h => h) _) rfl inner),
            trivial⟩
        · -- `execve` (59): refused in place, or the child exits; a commit ends the window.
          have nr : Engine.syscallNumber call.entry.context = 59 := BitVec.eq_of_toNat_eq n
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
          obtain ⟨_, facts⟩ := src.machine.procs
          obtain ⟨result, effect⟩ := Procs.ExecCall.dispatch_descriptors src.machine facts call nr ran
          cases out : r.outcome with
          | returns v =>
            obtain ⟨row, tables, _⟩ := effect.refused v out
            refine ⟨fun t found' => ⟨call.task, found, ?_⟩, .of_tables tables⟩
            rw [found'] at row
            exact Option.some.inj row
          | executes ip sp => exact (stays ip sp out).elim
          | exits =>
            -- Copy (`KfSigkill.completeSyscall_exits_kill`): the engine accepts the exit only once
            -- the caller is exiting, so the child is outside after the step.
            simp only [Engine.completeSyscall, Rseq.guardTransition, out] at done_
            repeat' (first | contradiction | split at done_)
            rename_i guard
            cases done_
            refine (next fun t found' => .inr ?_).elim
            simp only [Bool.or_eq_true, not_or] at guard
            by_cases live : t.exitWork.isNone = true
            · exact (guard.1 (by rw [found']; simp [live])).elim
            · unfold Task.exitWork at live
              split at live
              · rename_i work ph
                exact ⟨work, ph⟩
              · simp at live
          | blocked => rw [out] at result; cases result
          | restores c f => exact (noRestore c f out).elim
    | @exit who task work r cur found phase =>
      rcases actor found with rfl | rfl
      · obtain ⟨t,lookup,_,alive,_⟩ := src.machine.pid1.pid1Process.task
        cases Option.some.inj (found.symm.trans lookup)
        simp [Task.exitWork,phase] at alive
      · exact (inside (fun _ eq => by cases Option.some.inj (found.symm.trans eq); exact .inr ⟨work,phase⟩)).elim
    | start _ found phase => exact (src.extra.prefixRest.noStarting _ _ _ _ found phase).elim

/-! ## The fork, the window and the exec -/

/-- At the fork the child's table is the unshared copy of PID 1's, which reserves no slot. -/
theorem clearAtFork {h s w pre f tail tid p} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (cut : h = pre ++ f :: tail) (birth : Birth pre f tid p) : Clear f.after.external tid := by
  obtain ⟨⟨v, invF⟩, srcF⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut
  obtain ⟨args,seen⟩ := birth.2.2.1
  obtain ⟨call,pending,num,_⟩ := birth.2.2.2.1
  obtain ⟨_,row,phase⟩ := pendingSyscall_lookup call
  have copy : ForkCopies f.before f.after tid call := by
    have reach := cut ▸ inv.reached
    have step := (CallSetup.last_segment reach).1
    rcases fork_observation_origin seen rfl rfl with ⟨a,decision,_⟩ |
        ⟨_,t,en,wait,_,hit,blocked,_⟩
    · rcases f with ⟨s',d,u',es'⟩
      change d = .reply a at decision
      subst d
      exact forkCopies_of_reply invF srcF.machine pending num step seen
    · cases Option.some.inj (row.symm.trans hit)
      rw [phase] at blocked
      contradiction
  obtain ⟨child, files, fs, found, _, _, childTab, _⟩ := copy.tables
  intro t at_ table tab n
  cases Option.some.inj (found.symm.trans at_)
  cases Option.some.inj (childTab.symm.trans tab)
  simp [FileTable.copy]

/-- From the fork through the last setup instruction the child's table reserves no slot. -/
theorem clearThroughSetup {h s w tid j pre f tail p} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (other : tid ≠ pid1) (cut : h = pre ++ f :: tail) (birth : Birth pre f tid p)
    (live : ∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid)
    (walk : Walk rules tid p f.after tail (.setup j) s) (atEnd : ¬ Outside s tid) :
    Clear s.external tid := by
  apply Or.resolve_left _ atEnd
  apply (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.LiveArchive ProvableZdr.Gate.Proof.Sub.ChildExecPath.along)
    (base := pre ++ [f]) walk ?_ (fun _ z => Outside z tid ∨ Clear z.external tid)
    (.inr (clearAtFork inv src cut birth))
  · intro hist w' v' k n e before facts after_ index held _ ran _ old
    by_cases outside : Outside e.after tid
    · exact .inl outside
    have inside : ¬ Outside e.before tid := fun gone => outside (outsideKept before facts other index ran gone)
    obtain ⟨row, keeps⟩ := clearStep before facts other index held inside outside ran
    exact .inr ((old.resolve_left inside).step row keeps)
  · intro xs x rest split
    have split' : h = ((pre ++ [f]) ++ xs) ++ x :: rest := by simp [cut,split]
    obtain ⟨⟨v,inv'⟩,src'⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src split'
    have index := live xs.length (by simp [split])
    exact ⟨v,inv',src',by simpa [split] using index,Contracts.Reply.after_edge inv split'⟩

/-- The committed exec leaves the child with a table that reserves no slot. -/
theorem clearAcrossExec {s u : KernelState} {answers es tid} (mi : MachineInv s)
    (hit : executed ⟨s,.reply answers,u,es⟩ tid = true) (step : Engine.step P s (.reply answers) = .next u es)
    (old : Clear s.external tid) : Clear u.external tid := by
  obtain ⟨ref, _, _, _, _⟩ := pending_at_exec mi hit
  obtain ⟨_, found, _⟩ := pendingSyscall_lookup ref
  obtain ⟨call, r, ip, sp, pending, nr, run, out, done_⟩ := KernelFrame.executed_handler mi step hit found
  obtain ⟨_, found, _⟩ := pendingSyscall_lookup call
  have atR := Sub.ExecIsolation.SeedReserved.exec_clear mi call nr run out (old _ found)
  have result := KernelFrame.childExecveFilesFilters mi call nr run
  have after := KernelFrame.completion result.1.1.ready result.2 done_
  exact atR.step (.of_childKept after.child) (.of_tables (storedTables (after.stored result.1.1.rseq)))

/-- `Src.SeedNoReserved`: at the accepted exec the child's table reserves no slot. -/
theorem noReserved {h s w answers u es tid} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.reply answers) = .next u es) (hit : executed ⟨s,.reply answers,u,es⟩ tid = true)
    {t : Task} {table : FileTable} (row : u.external.task? tid = some t)
    (tab : u.external.fileTable? t.fileTable = some table) (n : Nat) : table.reserved.contains n = false := by
  obtain ⟨pre,f,tail,p,cut,birth,live,walk,_,_,_⟩ :=
    channels_at_exec inv src.machine src.extra.childTrack hit step
  obtain ⟨call,_,nr,other,_⟩ := pending_at_exec src.machine hit
  have atS := clearThroughSetup inv src other cut birth live walk
    (OutsideFrame.pending_inside src.machine other call nr)
  exact clearAcrossExec src.machine hit step atS t row table tab n

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedReserved
