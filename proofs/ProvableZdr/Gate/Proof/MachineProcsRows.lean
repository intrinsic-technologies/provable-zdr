import ProvableZdr.Gate.Proof.MachineProcs

/-! The process field across any replacement of the task table that keeps, row by row, what the
table checks read. One theorem then covers saved-context changes of any task (user, parked,
trapped, syscall, interrupted, starting), whether the row is written with `setTask` or
`modifyTask`. -/

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- What `tasksValid` reads from a phase. Runnable and saved-context phases are alike. -/
inductive PhaseKind where
  | calm
  | blocked (wait : Wait)
  | exiting (work : Task.ExitWork)
  | exec

def phaseKind : Task.Phase → PhaseKind
  | .blocked _ wait => .blocked wait
  | .exiting work => .exiting work
  | .exec => .exec
  | .user | .parked _ | .syscall _ | .interrupted _ _ | .trapped _ | .starting _ _ => .calm

/-- Everything `tasksValid` and `processesValid` read from one task row. The restartable
sequence fields enter only through the two checks made on them. -/
def rowView (t : Task) :=
  (phaseKind t.phase, t.process, t.space, t.fileTable, t.fsContext,
    t.rseq.all RseqRegistration.valid, (!t.rseqNotify || t.rseq.isSome))

theorem kind_exec {p q : Task.Phase} (h : phaseKind p = phaseKind q) :
    (p == .exec) = (q == .exec) := by
  cases p <;> cases q <;> first | rfl | (simp [phaseKind] at h)

theorem kind_exitWork {a b : Task} (h : phaseKind a.phase = phaseKind b.phase) :
    a.exitWork = b.exitWork := by
  unfold Task.exitWork
  cases pa : a.phase <;> cases pb : b.phase <;> rw [pa,pb] at h <;>
    first | rfl | (simp [phaseKind] at h; subst h; rfl) | (simp [phaseKind] at h)

theorem kind_holdsResources {a b : Task} (h : phaseKind a.phase = phaseKind b.phase) :
    a.holdsResources = b.holdsResources := by
  unfold Task.holdsResources
  rw [kind_exitWork h]

section Rows
variable {k : KernelData} {m : Std.TreeMap Tid Task compare}

theorem view_lookup {α : Type}
    (view : ∀ key, (m.get? key).map rowView = (k.task? key).map rowView) (key : Tid)
    (f : Option Task → α) (same : ∀ a b, rowView a = rowView b → f (some a) = f (some b)) :
    f (m.get? key) = f (k.task? key) := by
  have v := view key
  cases hm : m.get? key with
  | none =>
    cases hk : k.task? key with
    | none => rfl
    | some b => rw [hm,hk] at v; exact absurd v (by simp)
  | some a =>
    cases hk : k.task? key with
    | none => rw [hm,hk] at v; exact absurd v (by simp)
    | some b =>
      rw [hm,hk] at v
      exact same a b (Option.some.inj v)

theorem view_mem (view : ∀ key, (m.get? key).map rowView = (k.task? key).map rowView)
    {key : Tid} (mem : key ∈ m) : key ∈ k.tasks := by
  have present : (m.get? key).isSome = true := Std.TreeMap.mem_iff_isSome_getElem?.mp mem
  have same := view_lookup view key Option.isSome (fun _ _ _ => rfl)
  exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (same ▸ present)

theorem view_contains (view : ∀ key, (m.get? key).map rowView = (k.task? key).map rowView)
    (key : Tid) : m.contains key = k.tasks.contains key := by
  have same : (m.get? key).isSome = (k.task? key).isSome :=
    view_lookup view key Option.isSome (fun _ _ _ => rfl)
  apply Bool.eq_iff_iff.mpr
  rw [Std.TreeMap.contains_iff_mem,Std.TreeMap.contains_iff_mem,
    Std.TreeMap.mem_iff_isSome_getElem?,Std.TreeMap.mem_iff_isSome_getElem?]
  change (m.get? key).isSome = true ↔ (k.task? key).isSome = true
  rw [same]

theorem view_rows {α : Type} (view : ∀ key, (m.get? key).map rowView = (k.task? key).map rowView)
    (project : Tid × Task → α)
    (same : ∀ key a b, rowView a = rowView b → project (key,a) = project (key,b)) :
    m.toList.map project = k.tasks.toList.map project := by
  let f := fun id t => project (id,t)
  have tables : (m.map f).Equiv (k.tasks.map f) := by
    apply Std.TreeMap.Equiv.of_forall_constGet?_eq
    intro key
    rw [Std.TreeMap.getElem?_map,Std.TreeMap.getElem?_map]
    change (m.get? key).map (f key) = (k.task? key).map (f key)
    exact view_lookup view key (fun o => o.map (f key)) (fun a b eq => congrArg some (same key a b eq))
  have values := congrArg (List.map Prod.snd) tables.toList_eq
  simpa [Std.TreeMap.toList_map,List.map_map,Function.comp_def,f] using values

theorem view_all (view : ∀ key, (m.get? key).map rowView = (k.task? key).map rowView)
    (test : Tid × Task → Bool)
    (same : ∀ key a b, rowView a = rowView b → test (key,a) = test (key,b)) :
    m.toList.all test = k.tasks.toList.all test := by
  have eq := congrArg (fun bs : List Bool => bs.all id) (view_rows view test same)
  simpa [List.all_map] using eq

theorem view_any (view : ∀ key, (m.get? key).map rowView = (k.task? key).map rowView)
    (test : Tid × Task → Bool)
    (same : ∀ key a b, rowView a = rowView b → test (key,a) = test (key,b)) :
    m.toList.any test = k.tasks.toList.any test := by
  have eq := congrArg (fun bs : List Bool => bs.any id) (view_rows view test same)
  simpa [List.any_map] using eq

end Rows

/-- Task validity reads each row only through `rowView`. -/
theorem tasksValid_rows {k : KernelData} (m : Std.TreeMap Tid Task compare)
    (view : ∀ key, (m.get? key).map rowView = (k.task? key).map rowView) :
    ({k with tasks := m} : KernelData).tasksValid = k.tasksValid := by
  let u : KernelData := {k with tasks := m}
  have look {α : Type} (key : Tid) (f : Option Task → α)
      (same : ∀ a b, rowView a = rowView b → f (some a) = f (some b)) :
      f (u.task? key) = f (k.task? key) := view_lookup view key f same
  have contains : (fun key => u.tasks.contains key) = (fun key => k.tasks.contains key) :=
    funext (view_contains view)
  have only (t : Tid) (pid : ProcessId) : u.onlyThread t pid = k.onlyThread t pid :=
    view_all view _ (fun key a b same => by
      have hp : a.process = b.process := congrArg (fun v => v.2.1) same
      dsimp only
      rw [hp])
  change u.tasksValid = _
  unfold KernelData.tasksValid KernelData.currentTask?
  refine congr (congrArg and (congr (congrArg and (congr (congrArg and (congr (congrArg and ?a) ?b)) ?c)) ?d)) ?e
  case a => exact congrArg (fun p => k.current.all p) contains
  case b =>
    change (k.current.bind u.task?).all _ = (k.current.bind k.task?).all _
    cases cur : k.current with
    | none => rfl
    | some t =>
      simp only [Option.bind_some]
      refine look t (fun o => o.all _) ?_
      intro a b same
      have hk : phaseKind a.phase = phaseKind b.phase := congrArg (fun v => v.1) same
      simp only [Option.all_some]
      cases pa : a.phase <;> cases pb : b.phase <;> rw [pa,pb] at hk <;>
        first | rfl | (simp [phaseKind] at hk)
  case c =>
    change k.current.all _ = k.current.all _
    apply congrArg (fun p => k.current.all p)
    funext t
    have inner : (fun task : Task => task.phase != .exec || u.onlyThread t task.process) =
        (fun task : Task => task.phase != .exec || k.onlyThread t task.process) :=
      funext fun task => by rw [only]
    rw [inner]
    refine look t (fun o => o.all _) ?_
    intro a b same
    have hk : phaseKind a.phase = phaseKind b.phase := congrArg (fun v => v.1) same
    have hp : a.process = b.process := congrArg (fun v => v.2.1) same
    simp only [Option.all_some,bne,kind_exec hk,hp]
  case d =>
    apply List.all_congr rfl
    rintro ⟨tid,work⟩
    dsimp only
    refine congrArg (fun b => _ && b) (look tid (fun o => o.any _) ?_)
    intro a b same
    simp only [Option.any_some,kind_exec (congrArg (fun v => v.1) same)]
  case e =>
    apply view_all view
    intro key a b same
    have hk : phaseKind a.phase = phaseKind b.phase := congrArg (fun v => v.1) same
    have hp : a.process = b.process := congrArg (fun v => v.2.1) same
    have hs : a.space = b.space := congrArg (fun v => v.2.2.1) same
    have hft : a.fileTable = b.fileTable := congrArg (fun v => v.2.2.2.1) same
    have hfs : a.fsContext = b.fsContext := congrArg (fun v => v.2.2.2.2.1) same
    have hr : a.rseq.all RseqRegistration.valid = b.rseq.all RseqRegistration.valid :=
      congrArg (fun v => v.2.2.2.2.2.1) same
    have hn : (!a.rseqNotify || a.rseq.isSome) = (!b.rseqNotify || b.rseq.isSome) :=
      congrArg (fun v => v.2.2.2.2.2.2) same
    have hres : a.holdsResources = b.holdsResources := kind_holdsResources hk
    dsimp only
    simp only [bne,kind_exec hk,hp,hs,hft,hfs,hr,hn,hres]
    cases pa : a.phase <;> cases pb : b.phase <;> rw [pa,pb] at hk <;>
      first | rfl | (simp [phaseKind] at hk; subst hk; rfl) | (simp [phaseKind] at hk)

/-- Process validity reads each task row only through its group. -/
theorem processesValid_rows {k : KernelData} (m : Std.TreeMap Tid Task compare)
    (view : ∀ key, (m.get? key).map rowView = (k.task? key).map rowView) :
    ({k with tasks := m} : KernelData).processesValid = k.processesValid := by
  let u : KernelData := {k with tasks := m}
  have look {α : Type} (key : Tid) (f : Option Task → α)
      (same : ∀ a b, rowView a = rowView b → f (some a) = f (some b)) :
      f (u.task? key) = f (k.task? key) := view_lookup view key f same
  have group {a b : Task} (same : rowView a = rowView b) : a.process = b.process :=
    congrArg (fun v => v.2.1) same
  have init (key : Tid) : (u.task? key).any (·.process == .namespaceInit) =
      (k.task? key).any (·.process == .namespaceInit) :=
    look key _ (fun a b same => by simp only [Option.any_some,group same])
  have parent (key : Tid) (pid : ProcessId) : (u.task? key).any (·.process != pid) =
      (k.task? key).any (·.process != pid) :=
    look key _ (fun a b same => by simp only [Option.any_some,group same])
  have members (pid : ProcessId) :
      u.tasks.toList.any (fun (_,task) => task.process == pid) =
      k.tasks.toList.any (fun (_,task) => task.process == pid) :=
    view_any view _ (fun key a b same => by dsimp only; rw [group same])
  change u.processesValid = _
  unfold KernelData.processesValid
  simp only [show u.namespaceReaper = k.namespaceReaper from rfl,
    show u.process? = k.process? from rfl,show u.processes = k.processes from rfl,
    init,parent,members]
  apply congrArg (fun b => _ && b)
  apply List.all_congr rfl
  rintro ⟨pid,p⟩
  dsimp only
  have lead : (u.task? pid.leaderTid).map (·.process) = (k.task? pid.leaderTid).map (·.process) :=
    look pid.leaderTid (fun o => o.map (·.process)) (fun a b same => congrArg some (group same))
  cases hu : u.task? pid.leaderTid with
  | none =>
    cases hk : k.task? pid.leaderTid with
    | none => rfl
    | some b => rw [hu,hk] at lead; simp at lead
  | some a =>
    cases hk : k.task? pid.leaderTid with
    | none => rw [hu,hk] at lead; simp at lead
    | some b =>
      rw [hu,hk] at lead
      have e : a.process = b.process := Option.some.inj lead
      dsimp only
      rw [e]

/-- Both restartable-sequence checks of a valid table hold on each of its rows. -/
theorem row_rseq {k : KernelData} {tid : Tid} {t : Task} (valid : k.tasksValid = true)
    (found : k.task? tid = some t) :
    t.rseq.all RseqRegistration.valid = true ∧ (!t.rseqNotify || t.rseq.isSome) = true := by
  unfold KernelData.tasksValid at valid
  have mem : (tid,t) ∈ k.tasks.toList := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 (tid,t) mem
  simp only [Bool.and_eq_true] at row
  exact ⟨row.1.1.2,row.1.2⟩

/-- A pending PID-1 fork in the new table was already pending in the old one. -/
theorem NoChildAtFork.of_rows {k : KernelData} (old : NoChildAtFork k)
    (m : Std.TreeMap Tid Task compare)
    (view : ∀ key, (m.get? key).map rowView = (k.task? key).map rowView)
    (entries : ∀ e, (m.get? pid1).bind (·.phase.syscallEntry?) = some e →
      (k.task? pid1).bind (·.phase.syscallEntry?) = some e) :
    NoChildAtFork {k with tasks := m} := by
  intro call _ number
  let u : KernelData := {k with tasks := m}
  have lookup : u.task? pid1 = some call.task := Option.get_mem call.present
  have pending : call.task.phase.syscallEntry? = some call.entry := Option.get_mem call.pending
  have before := entries call.entry (by
    change (u.task? pid1).bind _ = _
    rw [lookup]
    exact pending)
  obtain ⟨t,found,saved⟩ := Option.bind_eq_some_iff.mp before
  have phase : t.phase = .syscall call.entry := by
    cases ph : t.phase <;> simp_all [Task.Phase.syscallEntry?]
  have current : k.current = some pid1 := call.selected
  obtain ⟨prior,priorFound,_,entry⟩ := pendingSyscall?_of current found phase
  have alone := old prior priorFound (by rw [entry]; exact number)
  exact alone.of_domains (u := u) (fun _ mem => view_mem view mem) (fun _ mem => mem)

/-- The validity view remembers the exact wait constructor for each blocked row. -/
theorem waits_of_rows {k : KernelData} (old : GateWaits k)
    (m : Std.TreeMap Tid Task compare)
    (view : ∀ key, (m.get? key).map rowView = (k.task? key).map rowView) :
    GateWaits {k with tasks := m} := by
  intro tid t e w found phase
  have atNew : m.get? tid = some t := found
  have eq := view tid
  rw [atNew] at eq
  cases before : k.task? tid with
  | none => simp [before] at eq
  | some prior =>
    rw [before] at eq
    have kinds := congrArg Prod.fst (Option.some.inj eq)
    change phaseKind t.phase = phaseKind prior.phase at kinds
    rw [phase] at kinds
    cases ph : prior.phase <;> simp [ph, phaseKind] at kinds
    subst_vars
    exact old tid prior _ _ before ph

/-- The process field across a row-preserving replacement of the task table. -/
theorem Facts.of_rows {k : KernelData} {child : Option Tid} (old : Facts k child)
    (m : Std.TreeMap Tid Task compare)
    (view : ∀ key, (m.get? key).map rowView = (k.task? key).map rowView)
    (entries : ∀ e, (m.get? pid1).bind (·.phase.syscallEntry?) = some e →
      (k.task? pid1).bind (·.phase.syscallEntry?) = some e) :
    Facts {k with tasks := m} child := by
  let u : KernelData := {k with tasks := m}
  refine ⟨old.domain.of_domains (u := u) (fun _ mem => view_mem view mem) (fun _ mem => mem),
    (tasksValid_rows m view).trans old.tasks,(processesValid_rows m view).trans old.groups,
    old.fork.of_rows m view entries,old.parents.of_processes (u := u) rfl,?_,old.noNotification,old.initParent.of_processes rfl, waits_of_rows old.waits m view⟩
  intro id t found
  have group : (m.get? id).map (·.process) = (k.task? id).map (·.process) :=
    view_lookup view id (fun o => o.map (·.process))
      (fun a b same => congrArg some (congrArg (fun v => v.2.1) same))
  have row : m.get? id = some t := found
  rw [row] at group
  cases hk : k.task? id with
  | none => rw [hk] at group; simp at group
  | some b =>
    rw [hk] at group
    have e : t.process = b.process := Option.some.inj group
    rw [e]
    exact old.leaders id b hk

/-- Replace one existing row by a row with the same view. -/
theorem Facts.setTask_view {k : KernelData} {child : Option Tid} (old : Facts k child)
    {tid : Tid} {t : Task} (found : k.task? tid = some t) (next : Task)
    (same : rowView next = rowView t)
    (calls : next.phase.syscallEntry? = none ∨ next.phase.syscallEntry? = t.phase.syscallEntry?) :
    Facts (k.setTask tid next) child := by
  have lookup (key : Tid) : (k.tasks.insert tid next).get? key =
      if tid = key then some next else k.task? key := task?_setTask k tid key next
  apply old.of_rows (k.tasks.insert tid next)
  · intro key
    rw [lookup]
    split
    · rename_i at_
      subst key
      rw [found]
      exact congrArg some same
    · rfl
  · intro e
    rw [lookup]
    split
    · rename_i at_
      subst tid
      rw [found]
      intro new
      rcases calls with none_ | kept
      · rw [Option.bind_some,none_] at new
        contradiction
      · rw [Option.bind_some,kept] at new
        exact new
    · exact id

/-- Edit one row in place, keeping its view. -/
theorem Facts.modifyTask_view {k : KernelData} {child : Option Tid} (old : Facts k child)
    (tid : Tid) (f : Task → Task)
    (same : ∀ t, k.task? tid = some t → rowView (f t) = rowView t)
    (calls : ∀ t, k.task? tid = some t →
      (f t).phase.syscallEntry? = none ∨ (f t).phase.syscallEntry? = t.phase.syscallEntry?) :
    Facts (k.modifyTask tid f) child := by
  have lookup (key : Tid) : (k.tasks.modify tid f).get? key =
      if tid = key then (k.task? tid).map f else k.task? key := task?_modifyTask k tid key f
  apply old.of_rows (k.tasks.modify tid f)
  · intro key
    rw [lookup]
    split
    · rename_i at_
      subst key
      cases found : k.task? tid with
      | none => rfl
      | some t => exact congrArg some (same t found)
    · rfl
  · intro e
    rw [lookup]
    split
    · rename_i at_
      subst tid
      cases found : k.task? pid1 with
      | none => exact id
      | some t =>
        intro new
        rcases calls t found with none_ | kept
        · rw [Option.map_some,Option.bind_some,none_] at new
          contradiction
        · rw [Option.map_some,Option.bind_some,kept] at new
          exact new
    · exact id

end ProvableZdr.Gate.Proof.Procs
