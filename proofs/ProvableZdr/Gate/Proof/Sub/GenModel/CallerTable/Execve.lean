import ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable.Group
import ProvableZdr.Gate.Proof.Machine.ChildExecve
import ProvableZdr.Gate.Proof.Machine.ChildCaseSteps

/-! # `execve` (59)

The committed part (`Execve.complete`) moves the caller's row to its group's leader TID, runs the
caller's cleanup, and then either kills the group (a loader failure) or installs the new image
under a fresh descriptor table, whose identifier is above every existing one and so is not `T`.
The part before (`Execve.execute`) only reads and requests an rseq refresh on the caller; the lone
gate child has no peers to stop. -/

namespace ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Files
open ProvableZdr.Gate.Proof

variable {T : FileTableId} {G : ProcessId}

namespace Kept

/-- The leader TID of a group other than namespace init's is not PID 1. -/
theorem leader_ne {p : ProcessId} (ne : p ≠ .namespaceInit) : p.leaderTid ≠ pid1 := by
  intro eq
  apply ne
  cases p with
  | mk val => exact congrArg ProcessId.mk (congrArg Tid.val eq)

/-- A row moves from one TID to another, which is selected (`execve`'s de-threading). -/
theorem rekey {k u : KernelData} {old new : Tid} {t : Task}
    (tasks : u.tasks = (k.tasks.erase old).insert new t) (tables : u.fileTables = k.fileTables)
    (current : u.current = some new) (oldNe : old ≠ pid1) (newNe : new ≠ pid1)
    (tab : t.fileTable ≠ T) (grp : t.process ≠ G) : Kept T G k u := by
  let m : KernelData := { k with tasks := k.tasks.erase old, current := none }
  have a : Kept T G k m := depart oldNe rfl rfl rfl
  have b : Kept T G m (m.setTask new t) := setTask_other newNe t tab grp
  have c : Kept T G (m.setTask new t) { m.setTask new t with current := some new } := select _ newNe
  exact (a.trans (b.trans c)).trans
    (of_same ⟨by rw [tasks]; rfl, by rw [tables]; rfl, by rw [current]⟩)

open scoped LinuxUserProofs.VM.FileTableOrder in
/-- A new descriptor table under an identifier above every existing one. -/
theorem newTable {k u : KernelData} {id : FileTableId} (tbl : FileTable)
    (fresh : id.val = 1 + k.fileTables.foldl (fun n id _ => max n id.val) 0)
    (tables : u.fileTables = k.fileTables.insert id tbl) (tasks : u.tasks = k.tasks)
    (current : u.current = k.current) : Kept T G k u := by
  intro ap
  obtain ⟨tT, found⟩ := Option.isSome_iff_exists.mp ap.held
  have ne : id ≠ T := by
    have below := ProvableZdr.Gate.Proof.Execs.table_below_fold k T tT found
    intro same
    rw [same] at fresh
    omega
  have lookup : u.fileTable? T = if compare id T = .eq then some tbl else k.fileTable? T := by
    simp only [KernelData.fileTable?, tables, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert]
  have look : u.fileTable? T = k.fileTable? T := by
    rw [lookup, ite_eq_right_iff.mpr (fun eq => (ne (Std.LawfulEqCmp.eq_of_compare eq)).elim)]
  have rows : ∀ t, u.task? t = k.task? t := by intro t; simp only [KernelData.task?, tasks]
  exact ⟨⟨by rw [current]; exact ap.away, fun t got => ap.init t (by rw [← rows]; exact got),
    fun other t nid got => ap.others other t nid (by rw [← rows]; exact got), look ▸ ap.held⟩,
    look, fun h => by rw [rows]; exact h⟩

/-- An installed exec image: a new row under a fresh descriptor table. -/
theorem installExec {k u : KernelData} {tid : Tid} {t : Task} {tbl : FileTable}
    (tasks : u.tasks = k.tasks.insert tid t)
    (tables : u.fileTables = k.fileTables.insert t.fileTable tbl)
    (current : u.current = k.current) (ne : tid ≠ pid1) (grp : t.process ≠ G)
    (fresh : t.fileTable.val = 1 + k.fileTables.foldl (fun n id _ => max n id.val) 0) :
    Kept T G k u := by
  intro ap
  obtain ⟨tT, found⟩ := Option.isSome_iff_exists.mp ap.held
  have tab : t.fileTable ≠ T := by
    have below := ProvableZdr.Gate.Proof.Execs.table_below_fold k T tT found
    intro same
    rw [same] at fresh
    omega
  let m : KernelData := { k with fileTables := k.fileTables.insert t.fileTable tbl }
  have a : Kept T G k m := newTable tbl fresh rfl rfl rfl
  have b : Kept T G m (m.setTask tid t) := setTask_other ne t tab grp
  exact (a.trans (b.trans (of_same ⟨by rw [tasks]; rfl, by rw [tables]; rfl, by rw [current]; rfl⟩))) ap

end Kept

/-! ## The loader's fatal exit -/

theorem From.execFatal {origin : KernelData} (ap : Apart T .namespaceInit origin) (file : FileId) :
    Walk.From (Kept T .namespaceInit) origin
      ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.fatal))))
  repeat' first
    | (with_reducible refine From.fatal (by assumption) _)
    | ctwalk

/-! ## The committed exec -/

set_option maxHeartbeats 1600000 in
/-- `Execve.complete` (a copy of `Receive.SafeOutcome.execveComplete` at `Kept`). -/
theorem act_complete (work : PendingExec) :
    Walk.Act (Kept T .namespaceInit) (Execve.complete work) := by
  intro ctx last out ran0
  unfold Execve.complete at ran0
  obtain ⟨callerId, c1, r1, ran1⟩ := run_bind_ok ran0
  obtain ⟨eq1, cur⟩ := run_getCurrent r1
  subst c1
  obtain ⟨caller, c2, r2, ran2⟩ := run_bind_ok ran1
  obtain ⟨eq2, fcur⟩ := run_getCurrentTask r2
  subst c2
  have found : ctx.kernel.task? callerId = some caller := by
    simpa [KernelData.currentTask?, cur] using fcur
  refine fun ap => ?_
  have callerNe : callerId ≠ pid1 := fun eq => ap.away (eq ▸ cur)
  have otherTable : caller.fileTable ≠ T := (ap.others callerId caller callerNe found).1
  have otherPid : caller.process ≠ .namespaceInit := (ap.others callerId caller callerNe found).2
  suffices h : Kept T .namespaceInit ctx.kernel last.kernel from h ap
  obtain ⟨_, c3, r3, ran⟩ := run_bind_ok ran2; cases r3
  dsimp only at ran
  split at ran
  · cases ran
  · let leader := caller.process.leaderTid
    have leaderNe : leader ≠ pid1 := Kept.leader_ne otherPid
    let kA := if callerId == leader then ctx.kernel else
      ctx.kernel.reparentChildren (ctx.kernel.childrenOf callerId) (some leader)
    let kB := kA.modifyProcess caller.process fun p => { p with exitedLeader := none, signalTarget := none }
    let ktB := kB.time
    let obsB := (kA.time.observations.get? (.threadCpu callerId)).elim
      (kA.time.observations.erase (.threadCpu callerId))
      ((kA.time.observations.erase (.threadCpu callerId)).insert (.threadCpu leader))
    let kC : KernelData := {
      kB with
      current := some leader
      pendingExecs := kB.pendingExecs.erase callerId
      namespaceReaper := if caller.process == .namespaceInit then leader else kB.namespaceReaper
      tasks := (kB.tasks.erase callerId).insert leader { caller with threadOrder := 0 }
      time := { ktB with observations := obsB }
    }
    have kkC : Kept T .namespaceInit ctx.kernel kC := by
      have kAkeep : Kept T .namespaceInit ctx.kernel kA := by
        unfold kA; split <;> first | exact .refl _ | exact Kept.reparentChildren _ _ _
      have kBkeep : Kept T .namespaceInit kA kB := Kept.modifyProcess _ _ _
      have kCkeep : Kept T .namespaceInit kB kC :=
        Kept.rekey (t := { caller with threadOrder := 0 }) rfl rfl rfl callerNe leaderNe
          otherTable otherPid
      exact (kAkeep.trans kBkeep).trans kCkeep
    obtain ⟨_, c4, r4, ran⟩ := run_bind_ok ran; cases r4
    obtain ⟨_, c5, r5, ran⟩ := run_bind_ok ran
    have k5 : Kept T .namespaceInit ctx.kernel c5.kernel :=
      From.cleanup (origin := ctx.kernel) leader caller _ kkC r5
    obtain ⟨_, c6, r6, ran⟩ := run_bind_ok ran
    have k6 : Kept T .namespaceInit ctx.kernel c6.kernel :=
      From.modifyCurrent (origin := ctx.kernel)
        (fun t => Rseq.clear { t with robustHead := 0, clearChildTid := 0 })
        (fun _ => rfl) (fun _ => rfl) k5 r6
    have fatalBody (file : FileId) {c : Context} {o l}
        (prior : Kept T .namespaceInit ctx.kernel c.kernel)
        (hf0 : ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run c =
          .ok (o, l)) :
        Kept T .namespaceInit ctx.kernel l.kernel :=
      From.execFatal ap file prior hf0
    cases work with
    | killed file _ => exact fatalBody file k6 ran
    | install file executable input choice layout stackLimit interpreter =>
      obtain ⟨failed, c7, r7, ran⟩ := run_bind_ok ran
      have k7 : Kept T .namespaceInit c6.kernel c7.kernel := by
        rw [Execs.reads_allocationFailed _ r7]; exact .refl _
      have k67 := k6.trans k7
      cases failed with
      | true =>
        simp only [↓reduceIte] at ran
        exact fatalBody file k67 ran
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at ran
        obtain ⟨_, c8, r8, ran⟩ := run_bind_ok ran; cases r8
        obtain ⟨_, c9, r9, ran⟩ := run_bind_ok ran; have eq9 := Walk.Reads.table r9
        obtain ⟨_, c10, r10, ran⟩ := run_bind_ok ran
        have eq10 : c10.kernel = c9.kernel := by
          unfold getProcess at r10; simp only [StateT.run_bind, StateT.run_get, pure_bind] at r10
          split at r10 <;> cases r10; rfl
        obtain ⟨curTask, c11, r11, ran⟩ := run_bind_ok ran
        obtain ⟨w, c12, r12, ran⟩ := run_bind_ok ran; cases ran
        have curPr : curTask.process ≠ .namespaceInit := by
          obtain ⟨_, f11⟩ := run_getCurrentTask r11
          rw [eq10, eq9] at f11
          have ap7 := (k67 ap).apart
          cases hcur7 : c7.kernel.current with
          | none => simp [KernelData.currentTask?, hcur7] at f11
          | some t7 =>
            have f7 : c7.kernel.task? t7 = some curTask := by
              simpa [KernelData.currentTask?, hcur7] using f11
            have ne7 : t7 ≠ pid1 := fun eq => ap7.away (eq ▸ hcur7)
            exact (ap7.others t7 curTask ne7 f7).2
        have rd := KernelData.releaseDepartedE_of_ok (run_liftGap r12)
        dsimp only
        refine k67.trans (Kept.trans ?_ (Kept.releaseDeparted otherTable rd))
        exact Kept.installExec rfl rfl rfl leaderNe curPr rfl

/-! ## The call -/

set_option maxHeartbeats 3200000 in
/-- `Execve.execute` by the lone child, from the kernel `k0` its handler starts in. -/
theorem execute_kept {k0 : KernelData} {tid : Tid} {task : Task} {raw : RawArguments}
    (ap : Apart T .namespaceInit k0) (current : k0.current = some tid)
    (found : k0.task? tid = some task) (child : tid ≠ pid1)
    (alone : ∀ other t, k0.task? other = some t → t.process = task.process → other = tid) :
    Execs.Outcomes (fun g => g = k0) (fun _ g => Kept T .namespaceInit k0 g)
      (Execve.execute raw) := by
  let cleared := k0.setTask tid (LinuxLemmas.Execve.limitCleared task)
  obtain ⟨tab, grp⟩ := ap.others tid task child found
  have kk01 : Kept T .namespaceInit k0 (k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task))) :=
    Kept.setTask_other child _ tab grp
  have kk01L : Kept T .namespaceInit k0 (cleared) :=
    Kept.setTask_other child _ tab grp
  have ret0 : ∀ (v : BitVec 64) g, g = k0 → Kept T .namespaceInit k0 g := by
    rintro _ _ rfl; exact .refl _
  have ret1 : ∀ (v : BitVec 64) g, g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) →
      Kept T .namespaceInit k0 g := by
    rintro _ _ rfl; exact kk01
  have retL (_ : task.credentials.processLimitFlag = .possible) : ∀ (v : BitVec 64) g, g = cleared →
      Kept T .namespaceInit k0 g := by
    rintro _ _ rfl; exact kk01L
  have currentTask0 : ∀ g, g = k0 → g.currentTask? = some task := by
    rintro g rfl; simp [KernelData.currentTask?, current, found]
  have current1 : ∀ g, g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)) → g.current = some tid := by
    rintro g rfl; exact current
  have leaf : ∀ work, Execs.Outcomes (fun g => g = k0.setTask tid (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared task)))
      (fun _ g => Kept T .namespaceInit k0 g) (Execve.complete work) := by
    intro work c l o eq1 runC
    exact kk01.trans (by rw [← eq1]; exact act_complete work runC)
  have peersEmpty : ((k0.threadsInOrder task.process).filter (fun x => x.1 != tid)).isEmpty =
      true := by
    rw [List.isEmpty_iff, List.filter_eq_nil_iff]
    rintro ⟨a, b⟩ mem
    unfold KernelData.threadsInOrder at mem
    obtain ⟨listed, grouped⟩ := List.mem_filter.mp (List.mem_mergeSort.mp mem)
    have was : k0.task? a = some b := by
      simpa only [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using
        Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed
    have same : b.process = task.process := by simpa using grouped
    simp [alone a b was same]
  intro ctx last out start ran
  exact Execs.Outcomes.execute (T := fun _ g => Kept T .namespaceInit k0 g) (raw := raw) current found
    peersEmpty ret0 retL ret1 leaf start ran

/-- `execve` (59) by the lone gate child. -/
theorem kept_execve {s : KernelState} {tid : Tid} {raw : RawArguments} {answers r}
    (mi : MachineInv s) (ap : Apart T .namespaceInit s.external)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (ran : Syscalls.execute s.external 59 raw answers (Engine.cpuInfo P) = .ok r) :
    Kept T .namespaceInit s.external r.kernel := by
  obtain ⟨cur, found, _⟩ := pendingSyscall_lookup call
  obtain ⟨_, only, _⟩ := ChildCases.childApart mi found child
  refine dispatch_at (handler := fun raw => growingStacks (Execve.execute raw)) rfl
    (fun body => ?_) ran
  have go : ∀ {ctx : Context} {last out}, ctx.kernel.tasks = s.external.tasks →
      ctx.kernel.fileTables = s.external.fileTables → ctx.kernel.current = s.external.current →
      (growingStacks (Execve.execute raw)).run ctx = .ok (out, last) →
      Kept T .namespaceInit ctx.kernel last.kernel := by
    intro ctx last out hT hF hC run
    unfold growingStacks at run
    dsimp only [StateT.run] at run
    generalize fuelEq : ctx.answers.length + 1 = fuel at run
    generalize stateEq : ctx.kernel = state at run hT hF hC ⊢
    generalize answersEq : ctx.answers = answers at run
    clear fuelEq stateEq answersEq
    induction fuel generalizing state answers with
    | zero => contradiction
    | succ fuel ih =>
      conv at run => lhs; whnf
      split at run
      · dsimp only at run
        split at run
        · exact (Kept.of_same (Same.grow ..)).trans
            (ih _ ((Same.grow ..).tasks.trans hT) ((Same.grow ..).tables.trans hF)
              ((Same.grow ..).current.trans hC) _ run)
        · contradiction
      · rename_i val mid accepted
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj run)
        have same : Same s.external state := ⟨hT, hF, hC⟩
        have ap0 : Apart T .namespaceInit state := (Kept.of_same same ap).apart
        have cur0 : state.current = some tid := hC.trans cur
        have found0 : state.task? tid = some call.task := by
          simpa only [KernelData.task?, hT] using found
        have alone0 : ∀ other t, state.task? other = some t → t.process = call.task.process →
            other = tid := by
          intro other t got grouped
          have got' : s.external.task? other = some t := by
            simpa only [KernelData.task?, hT] using got
          rcases only other t got' with rfl | rfl
          · rfl
          · obtain ⟨_, grp⟩ := ap0.others tid call.task child found0
            exact (grp (grouped ▸ (ap0.init t got).2.1)).elim
        have done := execute_kept ap0 cur0 found0 child alone0 rfl accepted
        exact done
      · contradiction
  exact go rfl rfl rfl body

end ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable
