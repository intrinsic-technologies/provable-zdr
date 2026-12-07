import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FsContexts
import ProvableZdr.Gate.Proof.Files.Dispatch

namespace ProvableZdr.Gate.Proof.Pid1Entries.FsContexts
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame

variable {q : FsContext → Prop}

theorem stored_table {k u} (frame : Stored k u) : u.fsContexts = k.fsContexts :=
  (congrArg KernelData.fsContexts frame.fields : (storage u).fsContexts = (storage k).fsContexts)

theorem stores_table {k u} (frame : StoreEdits k u) : u.fsContexts = k.fsContexts := by
  induction frame with
  | refl => rfl
  | page copy =>
    unfold KernelData.copyFilePage at copy
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
    obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copy
    rfl
  | backing => rfl
  | trans _ _ a b => exact b.trans a

theorem grows_table {k u} (frame : Grows k u) : u.fsContexts = k.fsContexts := by
  apply frame.induct_state (A := fun g => g.fsContexts = k.fsContexts) rfl
  intro v id start count region _ prior
  unfold StackGrowth.grow
  split <;> exact prior

private theorem runContexts {k u} (edits : RunEdits k u) : u.fsContexts = k.fsContexts := by
  induction edits with
  | generated frame =>
    obtain ⟨_,eq | ⟨_,_,_,_,_,_,eq⟩⟩ := frame.changes <;> rw [eq] <;> rfl
  | repair copy =>
    exact repair_table copy
  | growth grow =>
    exact grow_table grow
  | syscall => rfl
  | groupExit _ _ _ => exact stored_table (Stored.groupExit ..)
  | trans _ _ a b => exact b.trans a

/-- Includes the default fatal signal path at the end of a run. -/
theorem All.run {s u i es} (all : All q s.external) (mi : MachineInv s)
    (step : Engine.step P s (.run i) = .next u es) : All q u.external :=
  of_table_eq (runContexts (run_edits mi step)) all

theorem All.schedule {s u tid es} (all : All q s.external) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es) : All q u.external :=
  of_table_eq (stored_table (KernelFrame.schedule mi step).stored) all

/-- A starting child may store its TID or fault during that store. Both preserve the context predicate. -/
theorem All.start {k u v addr} (all : All q k) (start : StartAt k u addr)
    (done_ : Stored u v) : All q v := by
  obtain ⟨mid,grows,stores⟩ := start.edits
  exact of_table_eq ((stored_table done_).trans ((stores_table stores).trans (grows_table grows))) all

/-- The full dispatched fork, including argument-selected failures and the final driver sweep. -/
theorem All.forkDispatch {k : KernelData} {owner args answers cpu r}
    (all : All q k) (current : k.current = some owner)
    (ran : Syscalls.execute k 57 args answers cpu = .ok r) : All q r.kernel := by
  have site : catalog.lookup 57 = some (Handler.returning fun _ => Fork.execute) := rfl
  obtain ⟨v,last,_,_,raw,_,sweep,post⟩ := Files.dispatch_return site ran
  rw [post]
  refine of_table_eq (q := q) (Files.driver_fs_contexts sweep) ?_
  rcases fork_result_bounds _ _ _ raw with negative | ⟨lo,hi⟩
  · rw [fork_nonpositive_keeps_kernel current (Int.le_of_lt negative) raw]
    exact all
  · obtain ⟨rest,packet,fresh⟩ := fork_answer_of_positive current (by omega) raw
    obtain ⟨parent,entry,group,space,files,fs,caller,phase,process,vm,table,context,spec⟩ := fork_success_lookups raw
    exact all.fork current caller phase process vm table context spec packet
      (show 1 < v.toInt.toNat by omega) (show v.toInt.toNat < pidMaxLimit by omega) fresh raw

private abbrev ReleaseContexts (q : FsContext → Prop) (k : KernelData) := All q k ∧ OnlyVsockSockets k

private theorem releaseFileContexts {k u : KernelData} {fd es} (old : ReleaseContexts q k)
    (ran : k.releaseOpenFileE fd = .ok (u,es)) : ReleaseContexts q u := by
  have fields := (privconst% ProvableZdr.Gate.Proof.Files.ReleaseTables ProvableZdr.Gate.Proof.Files.one_tables) old.2 ran
  exact ⟨of_table_eq (congrArg (fun p => p.2.2) fields) old.1, (Files.release_one_survivors old.2 ran).protocols old.2⟩

private theorem releaseRules (base : KernelData) : ReleaseRules base (ReleaseContexts q) := by
  constructor
  · intro k kept id f
    exact ⟨of_table_eq rfl kept.1,kept.2⟩
  · intro k kept time last eq
    rcases eq with rfl | rfl <;> exact ⟨of_table_eq rfl kept.1,kept.2⟩
  · rintro k fd kept ⟨u,es⟩ ran
    rw [KernelData.releaseOpenFileCheckedE_eq] at ran
    split at ran <;> first | contradiction | exact releaseFileContexts kept ran
  · rintro k fd kept ⟨u,es⟩ ran
    exact releaseFileContexts kept ran
  · intro k kept t sp ft fs _ _ directories
    rcases directories with rfl | ⟨rfl,_⟩
    · exact ⟨of_table_eq rfl kept.1,kept.2⟩
    · exact ⟨kept.1.erase rfl,kept.2⟩

/-- File release can remove the departing task's context. Each surviving context keeps its
predicate, and the socket table still contains only VSOCK sockets. -/
theorem All.releaseDeparted {k u : KernelData} {task es} (all : All q k)
    (net : OnlyVsockSockets k) (ran : k.releaseDepartedE [task] = .ok (u, es)) :
    All q u ∧ OnlyVsockSockets u :=
  release_fold (releaseRules k) ⟨all, net⟩ ran

/-- Releasing a departing task may erase its filesystem context. Every surviving context satisfies the source predicate after file release and driver finalization. -/
theorem All.release {k u tid task work} (all : All q k) (net : OnlyVsockSockets k)
    (release : ExitRelease k u tid task work) : All q u := by
  obtain ⟨v,base,events,grows,defined,ran,_⟩ := release
  have sockets := grows.induct_state (A := OnlyVsockSockets) net (by
    intro k id start n region _ old
    unfold StackGrowth.grow
    split <;> exact old)
  have before : All q v := of_table_eq (grows_table grows) all
  have initial : ReleaseContexts q base := by
    rw [defined]
    exact ⟨before,sockets⟩
  exact (initial.1.releaseDeparted initial.2 ran).1

/-- Publishing a child's status, including the immediate-reap case, preserves all
filesystem context rows. -/
theorem All.notify {k u tid task} (all : All q k) (notify : ExitNotify k u tid task) :
    All q u := by
  obtain ⟨v,status,reported,grows,_,choice⟩ := notify
  have retained : (VM.retireExitTask v tid task.process).fsContexts = v.fsContexts := by
    unfold VM.retireExitTask KernelData.rememberLeader KernelData.retireSignalTarget
    repeat' first | rfl | split | dsimp only [Id.run]
  rcases choice with rfl | rfl <;> exact of_table_eq (retained.trans (grows_table grows)) all

/-- The robust-list walk, child-TID store and stack-growth retries in the cleanup
stage preserve the source filesystem contexts. -/
theorem All.exitCleanup {s : KernelState} {tid task work answers r} (all : All q s.external)
    (mi : MachineInv s) (current : s.external.current = some tid) (found : s.external.task? tid = some task)
    (stage : work.stage = .cleanup)
    (ran : runOutcome s.external answers (advanceExit work) (Engine.cpuInfo P) = .ok r) :
    All q r.kernel := by
  obtain ⟨child,facts⟩ := mi.procs
  obtain ⟨last,body,eq⟩ := Walk.runOutcome_ok ran
  rw [eq]
  unfold advanceExit at body
  apply stack_retries (Q := fun _ k => All q k) _ body
  intro ctx last out growth accepted
  have prior := growth.induct_state (A := fun k => Procs.Facts k child) facts
    (fun _ _ _ _ _ _ p => p.grow ..)
  have owner : ctx.kernel.task? tid = some task := by simpa only [KernelData.task?,growth.quiet.tasks] using found
  obtain ⟨_,mid,next,frame,after⟩ := Procs.exit_cleanup_body prior (growth.quiet.current.trans current) owner stage accepted
  have before : All q ctx.kernel := of_table_eq (grows_table growth) all
  rw [after]
  cases frame
  exact before

/-- Every stage of an accepted child exit reply preserves the predicate on surviving contexts. -/
theorem All.exitReply {s u : KernelState} {tid task work answers r es}
    (all : All q s.external) (mi : MachineInv s) (current : s.external.current = some tid)
    (found : s.external.task? tid = some task) (phase : task.phase = .exiting work)
    (ran : runOutcome s.external answers (advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : All q u.external := by
  cases stage : work.stage with
  | cleanup =>
    obtain ⟨departs,outcome⟩ := childExitDeparts mi current found phase ran
    have ready := departs.ready (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
    have stored := (completion ready outcome.1 done_).stored
      (mi.childCalls.rseq.of_departs (u := {s with external := r.kernel}) departs)
    exact of_table_eq (stored_table stored) (all.exitCleanup mi current found stage ran)
  | release =>
    obtain ⟨exits,frame⟩ := exit_release_result mi.pid1.noKvm mi.sockets current found stage ran
    rw [completed_exit exits done_]
    exact all.release mi.sockets frame
  | notify =>
    obtain ⟨exits,frame⟩ := exit_notify_result mi current found phase stage ran
    rw [completed_exit exits done_]
    exact all.notify frame

end ProvableZdr.Gate.Proof.Pid1Entries.FsContexts
