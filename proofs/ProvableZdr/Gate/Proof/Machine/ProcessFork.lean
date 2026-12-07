import ProvableZdr.Gate.Proof.Machine.ForkRows
import ProvableZdr.Gate.Proof.Machine.ProcessReply

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs
open scoped LinuxUserProofs.VM.FileTableOrder

private theorem natOrder {α : Type} [Ord α] (key : α → Nat)
    (same : ∀ a b : α, compare a b = compare (key a) (key b)) :
    Std.TransCmp (compare : α → α → Ordering) where
  eq_swap := by intros; simp only [same]; exact Std.OrientedCmp.eq_swap
  isLE_trans := by
    intros
    simp only [same] at *
    exact Std.TransCmp.isLE_trans (by assumption) (by assumption)

local instance : Std.TransCmp (compare : AddressSpaceId → AddressSpaceId → Ordering) :=
  natOrder AddressSpaceId.val (by rintro ⟨a⟩ ⟨b⟩; simp [compare, instOrdAddressSpaceId.ord])
local instance : Std.TransCmp (compare : FsContextId → FsContextId → Ordering) :=
  natOrder FsContextId.val (by rintro ⟨a⟩ ⟨b⟩; simp [compare, instOrdFsContextId.ord])

local instance : Std.LawfulEqCmp (compare : ProcessId → ProcessId → Ordering) := ⟨by
  rintro ⟨a⟩ ⟨b⟩ eq
  simp only [Ord.compare, instOrdProcessId.ord, Ordering.then_eq] at eq
  exact congrArg ProcessId.mk (Std.LawfulEqCmp.eq_of_compare (cmp := compare) eq)⟩

namespace ForkRows
variable {k u : KernelData} {id : Tid} {parent child : Task} {group newGroup : Process}
    (rows : ForkRows k u pid1 id parent child group newGroup)
include rows

private theorem taskAt (q : Tid) : u.task? q =
    if id = q then some child else if pid1 = q then (k.task? q).map forkSettled else k.task? q :=
  rows.task?_eq q

private theorem groupAt (q : ProcessId) :
    u.process? q = if id.toProcessId = q then some newGroup else k.process? q := by
  simp only [KernelData.process?, rows.groups, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert,
    Std.compare_eq_iff_eq]

private theorem id_ne_init : id.toProcessId ≠ .namespaceInit := by
  intro eq
  have one : id.val = 1 := congrArg ProcessId.val eq
  have := rows.bounds.1
  omega

/-- At a successful PID-1 fork the task table consists of the still-calling
parent and the parked child. Both resource triples are present after allocation. -/
theorem tasksValid (old : k.tasksValid = true) (solo : ProcessDomain k none)
    (found : k.task? pid1 = some parent) {entry} (calling : parent.phase = .syscall entry)
    (leader : parent.process = .namespaceInit) (selected : u.current = some pid1)
    (empty : k.pendingExecs.isEmpty = true) : u.tasksValid = true := by
  have diff : id ≠ pid1 := fun h => rows.id_ne_init (congrArg Tid.toProcessId h)
  have parentAt : u.task? pid1 = some (forkSettled parent) := by simp [rows.task?_owner diff, found]
  have cur : u.currentTask? = some (forkSettled parent) := by
    simp only [KernelData.currentTask?, selected, Option.bind_some, parentAt]
  have contains : u.tasks.contains pid1 = true := Std.TreeMap.mem_iff_contains.mp
    (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some parentAt))
  have noExec : u.pendingExecs.toList = [] := by
    apply List.isEmpty_iff.mp
    rw [Std.TreeMap.isEmpty_toList, rows.execs, empty]
  obtain ⟨sp, ft, fs, spaces, tables, contexts⟩ := rows.resources
  obtain ⟨ctx, parked⟩ := rows.parked
  have reg := row_rseq old found
  unfold KernelData.tasksValid at old ⊢
  simp only [Bool.and_eq_true] at old
  have parentRow := List.all_eq_true.mp old.2 (pid1, parent)
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
  simp only [calling, Task.holdsResources, Task.exitWork, Bool.and_eq_true, Bool.and_true] at parentRow
  simp only [selected, Option.all_some, cur, forkSettled, calling, contains, parentAt, noExec, List.all_nil,
    Bool.true_and, Bool.and_true]
  apply List.all_eq_true.mpr
  rintro ⟨q, t⟩ member
  have atTask : u.task? q = some t := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
  rw [rows.taskAt] at atTask
  split at atTask
  · rename_i atChild
    subst q
    cases atTask
    have here := rows.groupAt id.toProcessId
    simp only [ite_true] at here
    simp [parked, Task.holdsResources, Task.exitWork, rows.leader, here, rows.alive, spaces, tables,
      contexts, rows.rseq, rows.refresh, reg.1, rows.bounds.2, Nat.zero_lt_of_lt rows.bounds.1]
    cases parent.rseq <;> simp
  · split at atTask
    · rename_i atParent
      subst q
      rw [found] at atTask
      cases atTask
      simp [forkSettled, calling, Task.holdsResources, Task.exitWork, leader, rows.groupAt,
        rows.id_ne_init, spaces, tables, contexts, Std.TreeMap.contains_insert, Bool.and_eq_true]
        at parentRow ⊢
      grind
    · rename_i notParent
      have mem : q ∈ k.tasks := Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some atTask)
      have only : q = pid1 := by simpa using solo.task q mem
      exact (notParent only.symm).elim

local macro "pidIds" : term => `(LinuxUser.KernelData.pidIdentitiesValid)

/-- A new process starts without a PID identity. The multiset of allocated
identities, and the upper bound on them, survive the insertion. -/
private theorem identities (solo : ProcessDomain k none) (old : pidIds k = true) : pidIds u = true := by
  let ids := fun (s : KernelData) => s.processes.toList.filterMap (fun x => x.2.pidIdentity)
  change (ids k).all (fun n => n < k.nextPidIdentity && (ids k).count n == 1) = true at old
  change (ids u).all (fun n => n < u.nextPidIdentity && (ids u).count n == 1) = true
  have filtered : k.processes.toList.filter (fun x => decide (¬ (id.toProcessId == x.1) = true)) = k.processes.toList := by
    apply List.filter_eq_self.mpr
    rintro ⟨q, g⟩ mem
    have got : k.process? q = some g := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
    have member : q ∈ k.processes := Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some got)
    obtain rfl : q = ProcessId.namespaceInit := by simpa using solo.group q member
    simp [rows.id_ne_init]
  have perm : (ids u).Perm (ids k) := by
    have inserted := Std.TreeMap.toList_insert_perm (t := k.processes) (k := id.toProcessId) (v := newGroup)
    rw [filtered] at inserted
    have picked := inserted.filterMap (fun x => x.2.pidIdentity)
    simpa only [ids, rows.groups, List.filterMap_cons, rows.identity] using picked
  apply List.all_eq_true.mpr
  intro identity mem
  have kept := List.all_eq_true.mp old identity (perm.mem_iff.mp mem)
  simpa only [rows.nextIdentity, perm.count_eq identity] using kept

theorem processesValid (old : k.processesValid = true) (solo : ProcessDomain k none)
    (parentAt : k.task? pid1 = some parent) (groupAt : k.process? .namespaceInit = some group)
    (lead : parent.process = .namespaceInit) (reaper : k.namespaceReaper = pid1)
    (clear : k.notifyingChild = none) (init : InitParent k) : u.processesValid = true := by
  have diff : id ≠ pid1 := fun eq => rows.id_ne_init (congrArg Tid.toProcessId eq)
  have top : u.task? pid1 = some (forkSettled parent) := by simp [rows.task?_owner diff, parentAt]
  have bottom : u.task? id = some child := by rw [rows.taskAt, if_pos rfl]
  have parentGroup : u.process? .namespaceInit = some group := by
    rw [rows.groupAt, ite_eq_right rows.id_ne_init, groupAt]
  have parentMem : (pid1, forkSettled parent) ∈ u.tasks.toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr top
  have childMem : (id, child) ∈ u.tasks.toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr bottom
  have parentMember : u.tasks.toList.any (fun x => x.2.process == ProcessId.namespaceInit) = true :=
    List.any_eq_true.mpr ⟨_, parentMem, by simp [forkSettled, lead]⟩
  have childMember : u.tasks.toList.any (fun x => x.2.process == id.toProcessId) = true :=
    List.any_eq_true.mpr ⟨_, childMem, by simp [rows.leader]⟩
  unfold KernelData.processesValid at old ⊢
  simp only [Bool.and_eq_true] at old ⊢
  refine ⟨⟨⟨rows.identities solo old.1.1.1, ?_⟩, ?_⟩, ?_⟩
  · simp [parentGroup, rows.reaper, reaper, top, forkSettled, lead]
  · rw [rows.notifying, clear]
    rfl
  · apply List.all_eq_true.mpr
    rintro ⟨q, g⟩ member
    have got : u.process? q = some g := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    rw [rows.groupAt] at got
    split at got
    · rename_i eq
      subst q
      cases got
      have number : id.toProcessId.val = id.val := rfl
      have leaderId : id.toProcessId.leaderTid = id := rfl
      simp only [number, leaderId, bottom, rows.leader, rows.hasLeader, rows.parentThread, top, forkSettled, lead,
        rows.alive, childMember, rows.bounds.2, Nat.zero_lt_of_lt rows.bounds.1, Option.all_some,
        Option.any_some, Option.isNone_none, Option.isSome_none, Bool.false_or, Bool.and_true,
        Bool.true_and, beq_self_eq_true, decide_true]
      exact bne_iff_ne.mpr (Ne.symm rows.id_ne_init)
    · have was : q ∈ k.processes := Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some got)
      obtain rfl : q = ProcessId.namespaceInit := by simpa using solo.group q was
      cases Option.some.inj (groupAt.symm.trans got)
      have valid := List.all_eq_true.mp old.2 (.namespaceInit, group)
        (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr groupAt)
      change k.task? pid1 = some parent at parentAt
      have leaderId : ProcessId.namespaceInit.leaderTid = pid1 := rfl
      simp [leaderId, parentAt, top, forkSettled, lead, init _ groupAt, parentMember, Bool.and_eq_true] at valid ⊢
      grind

end ForkRows
/-- The pending fork restriction is needed before allocation, and is recovered
after the caller returns to user mode. Between those two points both rows exist. -/
private theorem fork_return_rows {k mid : KernelData} {index}
    (old : Facts k index) (solo : ProcessDomain k none)
    (call : KernelData.PendingSyscall k pid1) (empty : k.pendingExecs.isEmpty = true)
    (reaper : k.namespaceReaper = pid1) (frame : ProvableZdr.Gate.Proof.ForkRows.Frame k mid) :
    ∃ child, mid.pendingExecs.isEmpty = true ∧
      ∀ post : KernelData.PendingSyscall mid pid1,
        Facts (mid.setTask pid1 {post.task with phase := .user}) child := by
  cases frame with
  | unchanged =>
    exact ⟨index, empty, fun post => (returned_facts post old.domain old.tasks old.groups old.parents
      old.leaders old.noNotification old.initParent old.waits).toFacts⟩
  | @allocated _ id parent child group newGroup other found groupFound resources rows =>
    have same : call.task = parent := Option.some.inj ((Option.get_mem call.present).symm.trans found)
    have phase : parent.phase = .syscall call.entry := by
      have saved := Option.get_mem call.pending
      change call.task.phase.syscallEntry? = some call.entry at saved
      rw [same] at saved
      cases ph : parent.phase <;> simp_all [Task.Phase.syscallEntry?]
    have lead := old.leaders pid1 parent found
    change parent.process = .namespaceInit at lead
    rw [lead] at groupFound
    have chosen := resources.1.trans call.selected
    have tasks := rows.tasksValid old.tasks solo found phase lead chosen empty
    have groups := rows.processesValid old.groups solo found groupFound lead reaper old.noNotification old.initParent
    have root : mid.process? .namespaceInit = k.process? .namespaceInit := by
      rw [rows.groupAt, ite_eq_right rows.id_ne_init]
    have init : InitParent mid := fun g got => old.initParent g (by rw [← root]; exact got)
    have waits : GateWaits mid := by
      intro tid t e w got why
      rw [rows.taskAt] at got
      split at got
      · cases got
        obtain ⟨ctx, parked⟩ := rows.parked
        rw [parked] at why
        contradiction
      · split at got
        · obtain ⟨v, row, rfl⟩ := Option.map_eq_some_iff.mp got
          exact old.waits tid v e w row why
        · exact old.waits tid t e w got why
    refine ⟨some id, rows.execs ▸ empty, fun post => (returned_facts post
      (solo.fork id child newGroup rows.tasks rows.groups) tasks groups
      (fork_parents old.parents rows.groups rows.parentThread)
      ((leaders_set (old.leaders.settle pid1) rows.leader).of_tables rows.tasks)
      (rows.notifying.trans old.noNotification) init waits).toFacts⟩

theorem fork_completed {s u : KernelState} {tid answers r es index} (mi : MachineInv s)
    (old : Facts s.external index) (call : KernelData.PendingSyscall s.external tid)
    (pending : s.external.pendingSyscall? tid = some call) (number : Engine.syscallNumber call.entry.context = 57)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : ∃ child, Facts u.external child := by
  have parent : tid = pid1 := by
    apply Classical.byContradiction
    intro other
    have listed := mi.childCalls.pending_number other call
    rw [number] at listed
    exact absurd listed (by decide)
  subst tid
  obtain ⟨frame, value, out⟩ := ProvableZdr.Gate.Proof.ForkRows.pending mi call number ran
  obtain ⟨child, empty, rows⟩ := fork_return_rows old (old.fork call pending number) call
    mi.childCalls.gate.noExec mi.pid1.pid1Process.reaper frame
  have ready := frame.ready (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
  exact ⟨child, complete_returning_of_rows rows empty ready out done_⟩

end ProvableZdr.Gate.Proof.Procs
