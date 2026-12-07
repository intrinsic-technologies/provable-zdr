import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Calls
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloAdmitted
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloProcess
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloStage
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Storage
import LinuxUserProofs.VM.ExitStaged
import LinuxUserProofs.VM.LoadFiles
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! The standalone frame at a pending engine call.

At every live admitted standalone prefix, a live engine task has no pending signal and no rseq
refresh, every open description is a pipe or a regular file and none writes the input pipe, the
kernel has no KVM object, and while the engine task is live, descriptors 0 to 2 resolve to pipes
and the host maps file identities (the loader sets the host facts and no handler writes them).

The walk follows `soloRobustAtPrefix`. Every decision but a pending reply is proved here. A
network packet keeps the tasks, tables and non-epoll descriptions, and a timer trigger needs a
timerfd, which the standalone kernel lacks. A run keeps the flags and table of its live caller,
or it traps, after which the only task is exiting. The exit stages keep the descriptions and
leave the task exiting. The pending reply is the named obligation `SoloSiteReplies`. -/
namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- An open description the standalone kernel may hold: a pipe that does not write `source`,
or a regular file opened without write access. -/
def SiteFileRow (source : PipeId) (f : OpenFile) : Prop :=
  (∃ p, f.target = .pipe p ∧ (p = source → ¬ f.Writable)) ∨ ((∃ i, f.target = .file i) ∧ f.writable? = none)

/-- Descriptor `fd` of `t` resolves to an open pipe description. -/
def PipeSlot (k : KernelData) (t : Task) (fd : Nat) : Prop :=
  ∃ table entry file p, k.fileTable? t.fileTable = some table ∧ table.descriptors.get? fd = some entry ∧
    k.openFiles.openFiles.get? entry.openFileId = some file ∧ file.target = .pipe p

/-- The standalone frame at a pending call. -/
structure SoloSite (tid : Tid) (source : PipeId) (k : KernelData) : Prop where
  calm : ∀ t, k.task? tid = some t → t.exitWork = none → t.signalPending = false ∧ t.rseqNotify = false
  files : ∀ id f, k.openFiles.openFiles.get? id = some f → SiteFileRow source f
  vms : k.drivers.kvm.vms.toList = []
  stdio : ∀ t, k.task? tid = some t → t.exitWork = none → ∀ fd < 3, PipeSlot k t fd
  host : ∀ t, k.task? tid = some t → t.exitWork = none → k.hostFacts.fileIdentitiesMapped = .known true

/-- Per-number obligation: an admitted reply to the engine's
pending allowed call keeps `SoloSite`. The allowed handlers create no KVM object and no
non-file description, keep descriptors 0 to 2, and their completion delivers or stages every
pending signal and clears the rseq refresh. -/
def SoloSiteReplies : Prop :=
  ∀ {loaded tid ports pre s ans u es} (call : KernelData.PendingSyscall s.external tid) (r : Syscalls.Result),
    Llama2c.PrefixSafe loaded tid ports → tid.toProcessId ≠ .namespaceInit →
    AdmittedEdges loaded pre s → (∀ e ∈ pre, Ladder.exitStatus? e.events = none) →
    SoloFacts tid s.external → SoloSite tid ports.source s.external →
    Llama2c.argsOk (Engine.syscallNumber call.entry.context).toNat
      (Engine.syscallArguments call.entry.context) = true →
    s.external.pendingSyscall? tid = some call →
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) ans (Engine.cpuInfo P) = .ok r →
    Engine.completeSyscall P s tid r = .next u es → Engine.step P s (.reply ans) = .next u es →
    Ladder.exitStatus? es = none → SoloSite tid ports.source u.external

/-- The descriptor half of `SoloSite`: what the raw handlers keep. -/
structure SoloSiteFiles (tid : Tid) (source : PipeId) (k : KernelData) : Prop where
  files : ∀ id f, k.openFiles.openFiles.get? id = some f → SiteFileRow source f
  vms : k.drivers.kvm.vms.toList = []
  stdio : ∀ t, k.task? tid = some t → t.exitWork = none → ∀ fd < 3, PipeSlot k t fd
  host : ∀ t, k.task? tid = some t → t.exitWork = none → k.hostFacts.fileIdentitiesMapped = .known true

theorem SoloSite.toFiles {tid source k} (h : SoloSite tid source k) : SoloSiteFiles tid source k :=
  ⟨h.files,h.vms,h.stdio,h.host⟩

/-- Per-number raw frames: the raw handler of the engine's pending
allowed call keeps the descriptor half of `SoloSite` at its raw result. The binders are those of
`SoloSiteReplies`; the completion and step binders are available but need not be used. -/
def SoloRawFileFrames : Prop :=
  ∀ {loaded tid ports pre s ans u es} (call : KernelData.PendingSyscall s.external tid) (r : Syscalls.Result),
    Llama2c.PrefixSafe loaded tid ports → tid.toProcessId ≠ .namespaceInit →
    AdmittedEdges loaded pre s → (∀ e ∈ pre, Ladder.exitStatus? e.events = none) →
    SoloFacts tid s.external → SoloSite tid ports.source s.external →
    Llama2c.argsOk (Engine.syscallNumber call.entry.context).toNat
      (Engine.syscallArguments call.entry.context) = true →
    s.external.pendingSyscall? tid = some call →
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) ans (Engine.cpuInfo P) = .ok r →
    Engine.completeSyscall P s tid r = .next u es → Engine.step P s (.reply ans) = .next u es →
    Ladder.exitStatus? es = none → SoloSiteFiles tid ports.source r.kernel

/-- Each live row at `tid` of `u` comes from a live row of `k` with the same flags and table. -/
def RowsFrom (tid : Tid) (k u : KernelData) : Prop :=
  ∀ t', u.task? tid = some t' → t'.exitWork = none → ∃ t, k.task? tid = some t ∧ t.exitWork = none ∧
    t'.signalPending = t.signalPending ∧ t'.rseqNotify = t.rseqNotify ∧ t'.fileTable = t.fileTable

theorem RowsFrom.of_tasks {tid k u} (tasks : u.tasks = k.tasks) : RowsFrom tid k u := by
  intro t row live
  exact ⟨t,by simpa only [KernelData.task?,tasks] using row,live,rfl,rfl,rfl⟩

namespace SoloSite

theorem noKvm {tid source k} (h : SoloSite tid source k) : VM.NoKvm k := by
  refine ⟨fun id f got o eq => ?_,h.vms⟩
  rcases h.files id f got with ⟨p,target,_⟩ | ⟨⟨i,target⟩,_⟩ <;> rw [target] at eq <;> cases eq

theorem noWriter {tid source k} (h : SoloSite tid source k) : k.pipeHasWriter source = false := by
  unfold KernelData.pipeHasWriter
  apply List.any_eq_false.mpr
  rintro ⟨id,f⟩ member
  have got : k.openFiles.openFiles.get? id = some f := by
    simpa only [Std.TreeMap.get?_eq_getElem?] using Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
  rcases h.files id f got with ⟨p,target,ro⟩ | ⟨⟨i,target⟩,_⟩
  · simp only [target,OpenTarget.testPipe,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    rintro ⟨same,writable⟩
    exact ro same writable
  · simp [target,OpenTarget.testPipe]

theorem of_rows {tid source k u} (old : SoloSite tid source k) (rows : RowsFrom tid k u)
    (tables : u.fileTables = k.fileTables) (files : u.openFiles = k.openFiles) (kvm : u.drivers.kvm = k.drivers.kvm)
    (host : u.hostFacts = k.hostFacts := by rfl) : SoloSite tid source u := by
  have table (id) : u.fileTable? id = k.fileTable? id := by simp only [KernelData.fileTable?,tables]
  refine ⟨fun t row live => ?_,fun id f got => old.files id f (by rw [← files]; exact got),
    by rw [kvm]; exact old.vms,fun t row live fd lt => ?_,fun t row live => ?_⟩
  · obtain ⟨b,before,alive,signal,notify,_⟩ := rows t row live
    rw [signal,notify]
    exact old.calm b before alive
  · obtain ⟨b,before,alive,_,_,same⟩ := rows t row live
    obtain ⟨tb,e,f,p,a,c,d,g⟩ := old.stdio b before alive fd lt
    exact ⟨tb,e,f,p,by rw [same,table]; exact a,c,by rw [files]; exact d,g⟩
  · obtain ⟨b,before,alive,_⟩ := rows t row live
    rw [host]; exact old.host b before alive

theorem of_eq {tid source k u} (old : SoloSite tid source k) (tasks : u.tasks = k.tasks)
    (tables : u.fileTables = k.fileTables) (files : u.openFiles = k.openFiles) (kvm : u.drivers.kvm = k.drivers.kvm)
    (host : u.hostFacts = k.hostFacts := by rfl) : SoloSite tid source u :=
  old.of_rows (.of_tasks tasks) tables files kvm host

/-- Staging or finishing an exit stage of the task keeps the descriptions and leaves it exiting. -/
theorem exiting {tid source} {k v : KernelData} (old : SoloSite tid source k) (w : Task.ExitWork)
    (files : v.openFiles = k.openFiles) (kvm : v.drivers.kvm = k.drivers.kvm) :
    SoloSite tid source {v.modifyTask tid (fun t => {t with phase := .exiting w}) with current := none} := by
  have dead : ∀ t, ({v.modifyTask tid (fun t => {t with phase := .exiting w}) with current := none} : KernelData).task? tid = some t →
      t.exitWork = none → False := by
    intro t row live
    change (v.modifyTask tid _).task? tid = some t at row
    rw [task?_modifyTask] at row
    simp only [ite_true,Option.map_eq_some_iff] at row
    obtain ⟨_,_,rfl⟩ := row
    simp [Task.exitWork] at live
  refine ⟨fun t row live => (dead t row live).elim,fun id f got => old.files id f ?_,?_,
    fun t row live => (dead t row live).elim,fun t row live => (dead t row live).elim⟩
  · rw [← files]; exact got
  · change v.drivers.kvm.vms.toList = []
    rw [kvm]; exact old.vms

/-! ### Decisions other than a run or a reply -/

private def mask (f : OpenFile) : OpenFile :=
  match f.target.testEpoll with
  | .is _ => {f with target := .epoll {}}
  | .isNot | .unknown => f

private theorem maskRow {source f g} (row : SiteFileRow source f) (eq : mask g = mask f) : g = f := by
  have plain : mask f = f := by
    rcases row with ⟨p,target,_⟩ | ⟨⟨i,target⟩,_⟩ <;> simp [mask,target,OpenTarget.testEpoll]
  rw [plain] at eq
  cases kind : g.target with
  | epoll st =>
    have bad : (mask g).target = .epoll {} := by simp [mask,kind,OpenTarget.testEpoll]
    rw [eq] at bad
    rcases row with ⟨p,target,_⟩ | ⟨⟨i,target⟩,_⟩ <;> rw [target] at bad <;> cases bad
  | _ => simpa [mask,kind,OpenTarget.testEpoll] using eq

theorem network {tid source s u id event log} (old : SoloSite tid source s.external)
    (step : Engine.step P s (.network id event) = .next u log) : SoloSite tid source u.external := by
  have view := EngineProjection.network_view step
  have tasks := congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.tasks) view
  have tables := congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.fileTables) view
  have kvm := congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.drivers.kvm) view
  have host := congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.hostFacts) view
  change u.external.hostFacts = s.external.hostFacts at host
  change u.external.tasks = s.external.tasks at tasks
  change u.external.fileTables = s.external.fileTables at tables
  change u.external.drivers.kvm = s.external.drivers.kvm at kvm
  have file (fid : OpenFileId) : (u.external.openFiles.openFiles.get? fid).map mask =
      (s.external.openFiles.openFiles.get? fid).map mask := by
    have eq := congrArg (fun v : EngineProjection.EngineSocketView => v.file fid) view
    exact eq
  have back {fid g} (got : u.external.openFiles.openFiles.get? fid = some g) :
      ∃ f, s.external.openFiles.openFiles.get? fid = some f ∧ g = f := by
    have eq := file fid
    rw [got] at eq
    cases before : s.external.openFiles.openFiles.get? fid with
    | none => rw [before] at eq; cases eq
    | some f =>
      rw [before] at eq
      exact ⟨f,rfl,maskRow (old.files fid f before) (Option.some.inj eq)⟩
  have fwd {fid f} (got : s.external.openFiles.openFiles.get? fid = some f) :
      u.external.openFiles.openFiles.get? fid = some f := by
    have eq := file fid
    rw [got] at eq
    cases after : u.external.openFiles.openFiles.get? fid with
    | none => rw [after] at eq; cases eq
    | some g =>
      rw [after] at eq
      rw [maskRow (old.files fid f got) (Option.some.inj eq)]
  have task (x) : u.external.task? x = s.external.task? x := by simp only [KernelData.task?,tasks]
  have table (x) : u.external.fileTable? x = s.external.fileTable? x := by
    simp only [KernelData.fileTable?,tables]
  refine ⟨fun t row live => old.calm t (by rw [← task]; exact row) live,fun fid g got => ?_,
    by rw [kvm]; exact old.vms,fun t row live fd lt => ?_,
    fun t row live => by rw [host]; exact old.host t (by rw [← task]; exact row) live⟩
  · obtain ⟨f,before,rfl⟩ := back got
    exact old.files fid g before
  · obtain ⟨tb,e,f,p,a,c,d,g⟩ := old.stdio t (by rw [← task]; exact row) live fd lt
    exact ⟨tb,e,f,p,by rw [table]; exact a,c,fwd d,g⟩

/-- A timer trigger needs a timerfd, which the standalone kernel lacks. -/
theorem trigger {tid source s u id ans log} (old : SoloSite tid source s.external)
    (step : Engine.step P s (.trigger id ans) = .next u log) : False := by
  rcases VM.engine_trigger_every P s id ans with rejected | ⟨opened,_,_,_,got,target,_⟩
  · rw [step] at rejected; contradiction
  · rcases old.files _ _ got with ⟨p,kind,_⟩ | ⟨⟨i,kind⟩,_⟩ <;> rw [kind] at target <;> cases target

theorem reapStep {tid source s u pid log} (old : SoloSite tid source s.external)
    (step : Engine.step P s (.reapExternal pid) = .next u log) : SoloSite tid source u.external := by
  simp only [Engine.step] at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  rename_i next reaped
  cases step
  unfold KernelData.reapExternal at reaped
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at reaped
  obtain ⟨_,_,_,_,rfl⟩ := reaped
  refine old.of_rows (fun t' row live => ?_) rfl rfl rfl
  change (s.external.reapProcess pid).tasks[tid]? = some t' at row
  simp only [KernelData.reapProcess,Std.TreeMap.getElem?_map] at row
  obtain ⟨before,found,rfl⟩ := Option.map_eq_some_iff.mp row
  refine ⟨before,found,?_⟩
  split <;> (try split) <;> simp_all [Task.exitWork] <;> rfl

/-! ### The run decision -/

/-- An instruction attempt changes only phases, so each row at `tid` keeps its flags and table. -/
def TaskKeeps (tid : Tid) (k v : KernelData) : Prop :=
  ∀ t', v.task? tid = some t' → ∃ t, k.task? tid = some t ∧
    t'.signalPending = t.signalPending ∧ t'.rseqNotify = t.rseqNotify ∧ t'.fileTable = t.fileTable

theorem TaskKeeps.trans {tid a b c} (ab : TaskKeeps tid a b) (bc : TaskKeeps tid b c) : TaskKeeps tid a c := by
  intro t row
  obtain ⟨m,mid,s1,n1,f1⟩ := bc t row
  obtain ⟨x,first,s2,n2,f2⟩ := ab m mid
  exact ⟨x,first,s1.trans s2,n1.trans n2,f1.trans f2⟩

theorem TaskKeeps.of_tasks {tid k u} (tasks : u.tasks = k.tasks) : TaskKeeps tid k u := by
  intro t row
  exact ⟨t,by simpa only [KernelData.task?,tasks] using row,rfl,rfl,rfl⟩

theorem TaskKeeps.set {tid k id t} (row : k.task? id = some t) (new : Task)
    (signal : new.signalPending = t.signalPending) (notify : new.rseqNotify = t.rseqNotify)
    (table : new.fileTable = t.fileTable) : TaskKeeps tid k (k.setTask id new) := by
  intro t' hit
  rw [task?_setTask] at hit
  split at hit
  · rename_i same
    subst same
    cases hit
    exact ⟨t,row,signal,notify,table⟩
  · exact ⟨t',hit,rfl,rfl,rfl⟩

theorem TaskKeeps.modify {tid} {k v : KernelData} (id : Tid) (f : Task → Task)
    (same : ∀ t, (f t).signalPending = t.signalPending ∧ (f t).rseqNotify = t.rseqNotify ∧
      (f t).fileTable = t.fileTable) (tasks : v.tasks = k.tasks) : TaskKeeps tid k (v.modifyTask id f) := by
  intro t' hit
  rw [task?_modifyTask] at hit
  split at hit
  · rename_i eq
    subst eq
    obtain ⟨t,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨t,by simpa only [KernelData.task?,tasks] using found,same t⟩
  · exact ⟨t',by simpa only [KernelData.task?,tasks] using hit,rfl,rfl,rfl⟩

theorem TaskKeeps.generated {tid k u} (frame : Files.GeneratedExternal k u) : TaskKeeps tid k u := by
  obtain ⟨b,same | ⟨id,t,trap,_,found,_,same⟩⟩ := frame.changes
  · exact .of_tasks (by rw [same])
  · rw [same]
    exact TaskKeeps.set (k := {k with backing := b}) found _ rfl rfl rfl

theorem TaskKeeps.repair {tid k u id trap} (ran : Attempt.repairWrite? k id trap = some u) : TaskKeeps tid k u := by
  unfold Attempt.repairWrite? at ran
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ran
  obtain ⟨_,_,_,_,_,_,_,_,_,copy,rfl⟩ := ran
  unfold KernelData.copyFilePage at copy
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
  obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copy
  exact TaskKeeps.modify _ _ (fun _ => ⟨rfl,rfl,rfl⟩) rfl

theorem TaskKeeps.growth {tid k u id trap fails} (grown : Attempt.growStack? k id trap fails = some u) :
    TaskKeeps tid k u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := growStack?_eq_some grown
  exact TaskKeeps.modify _ _ (fun _ => ⟨rfl,rfl,rfl⟩) (Quiet.grow ..).tasks

/-- The descriptions, tables and KVM objects are unchanged by an instruction's edits. -/
theorem runEdits_files {k u : KernelData} (edits : KernelFrame.RunEdits k u) :
    u.openFiles = k.openFiles ∧ u.fileTables = k.fileTables ∧ u.drivers.kvm = k.drivers.kvm := by
  induction edits with
  | generated frame =>
    obtain ⟨_, rfl | ⟨_,_,_,_,_,_,rfl⟩⟩ := frame.changes <;> exact ⟨rfl,rfl,rfl⟩
  | repair repaired =>
    unfold Attempt.repairWrite? at repaired
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at repaired
    obtain ⟨_,_,_,_,_,_,_,_,mid,copy,rfl⟩ := repaired
    unfold KernelData.copyFilePage at copy
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
    obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copy
    exact ⟨rfl,rfl,rfl⟩
  | growth grew =>
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := growStack?_eq_some grew
    refine ⟨?_,?_,?_⟩ <;> (unfold StackGrowth.grow; split <;> rfl)
  | syscall => exact ⟨rfl,rfl,rfl⟩
  | @groupExit k pid proc sig _ _ =>
    have keep := KernelFrame.Stored.groupExit k pid proc (.killed sig true) (k.threadsInOrder pid)
    have a := congrArg KernelData.openFiles keep.fields
    have b := congrArg KernelData.fileTables keep.fields
    have c := congrArg (fun k : KernelData => k.drivers.kvm) keep.fields
    exact ⟨a,b,c⟩
  | trans _ _ h k => exact ⟨k.1.trans h.1,k.2.1.trans h.2.1,k.2.2.trans h.2.2⟩

/-- The host facts are unchanged by an instruction's edits. -/
theorem runEdits_host {k u : KernelData} (edits : KernelFrame.RunEdits k u) : u.hostFacts = k.hostFacts := by
  induction edits with
  | generated frame =>
    obtain ⟨_, rfl | ⟨_,_,_,_,_,_,rfl⟩⟩ := frame.changes <;> rfl
  | repair repaired =>
    unfold Attempt.repairWrite? at repaired
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at repaired
    obtain ⟨_,_,_,_,_,_,_,_,mid,copy,rfl⟩ := repaired
    unfold KernelData.copyFilePage at copy
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
    obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copy
    rfl
  | growth grew =>
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := growStack?_eq_some grew
    unfold StackGrowth.grow
    split <;> rfl
  | syscall => rfl
  | @groupExit k pid proc sig _ _ =>
    have kept := congrArg KernelData.hostFacts
      (KernelFrame.Stored.groupExit k pid proc (.killed sig true) (k.threadsInOrder pid)).fields
    exact kept
  | trans _ _ h k => exact k.trans h

private theorem userLive {t : Task} (user : t.phase.isUser = true) : t.exitWork = none := by
  unfold Task.exitWork
  cases p : t.phase <;> rw [p] at user <;> simp_all [Task.Phase.isUser]

private theorem threadsAlone {k : KernelData} {t : Tid} {task : Task} (alone : k.tasks.toList = [(t,task)]) :
    k.threadsInOrder task.process = [(t,task)] := by
  change ((k.tasks.toList.filter _).mergeSort _) = _
  simp [alone]

/-- A run keeps the flags and table of its live caller, or traps and stages the exit of the
only task. Copy of `soloRunEdits`, with the task rows next to `SoloOwners`. -/
theorem run {loaded tid launch lim body sys user ports past s u i es source}
    (stand : Llama2c.LaunchFor engineElf loaded tid launch lim body sys user ports)
    (safe : Llama2c.PrefixSafe loaded tid ports) (history : AdmittedEdges loaded past s)
    (prior : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (owners : SoloOwners tid s.external) (actions : Files.defaultActions s.external)
    (old : SoloSite tid source s.external) (edits : KernelFrame.RunEdits s.external u.external)
    (step : Engine.step P s (.run i) = .next u es) (alive : Ladder.exitStatus? es = none) :
    SoloSite tid source u.external := by
  obtain ⟨files,tables,kvm⟩ := runEdits_files edits
  have host := runEdits_host edits
  let R (k v : KernelData) := SoloOwners tid k →
    SoloOwners tid v ∧ TaskKeeps tid k v ∧ ∀ t, k.task? tid = some t → t.exitWork = none
  have attempt := @Files.attempt_relation (TaskKeeps tid) TaskKeeps.trans
    (fun s u stamp fault ran => .generated (generatedPlatformFrame s u stamp fault ran))
    (fun h => .repair h) (fun h => .growth h)
  rcases Files.run_relation_or_trapped R
      (@fun _ _ x i caller h base => ⟨base.attempt caller h,attempt i caller h,fun t row => by
        have who := (base.owner _ _ (TaskAt.lookup caller.toTaskAt)).1
        subst x
        cases Option.some.inj ((TaskAt.lookup caller.toTaskAt).symm.trans row)
        exact userLive caller.user⟩)
      (fun caller entry h base => by
        obtain ⟨next,keeps,live⟩ := h base
        exact ⟨next.phase (TaskAt.lookup caller.toTaskAt) _,
          keeps.trans (TaskKeeps.set (TaskAt.lookup caller.toTaskAt) _ rfl rfl rfl),live⟩) step with
    result | ⟨id,sr,mid,cause,ref,_,_,ran,_,result,done_⟩
  · obtain ⟨_,keeps,live⟩ := result owners
    refine old.of_rows (fun t' row alive' => ?_) tables files kvm host
    obtain ⟨t,found,signal,notify,table⟩ := keeps t' row
    exact ⟨t,found,live t found,signal,notify,table⟩
  · obtain ⟨valid,_,_⟩ := result owners
    obtain ⟨task,row,phase⟩ := Procs.attempt_trap_phase i sr ran
    cases Option.some.inj ((TaskAt.lookup ref).symm.trans row)
    have outcome : Attempt.run P s sr i = .completed mid ∨ Attempt.run P s sr i = .syscall mid ∨
        ∃ trap, Attempt.run P s sr i = .trap trap mid := .inr (.inr ⟨cause,ran⟩)
    have groups := (Files.attempt_processes generatedPlatformFrame i sr outcome).2.1
    have who := (owners.owner _ _ (TaskAt.lookup sr.toTaskAt)).1
    subst id
    have ordinary : ref.task.process ≠ .namespaceInit := by
      rw [(valid.owner _ _ (TaskAt.lookup ref)).2]
      intro eq
      exact (Nat.ne_of_gt stand.child.1) (congrArg ProcessId.val eq)
    obtain ⟨proc,sig,found,rfl,_⟩ := valid.liveTrapStaged ref ordinary
      (fun pid p seen => actions pid p (by simpa only [KernelData.process?,groups] using seen))
      phase (terminalTrapFiles safe history prior sr ref ran) alive done_
    have alone := valid.singleton (TaskAt.lookup ref)
    obtain ⟨staged,_⟩ := VM.trappedGroup_tables (TaskAt.lookup ref) alone found phase (.killed sig true)
    refine old.of_rows (fun t' row' live => ?_) tables files kvm host
    change (VM.startGroupExitMembers mid.external ref.task.process proc (.killed sig true)
      (mid.external.threadsInOrder ref.task.process)).task? tid = some t' at row'
    rw [threadsAlone alone] at row'
    change (VM.startGroupExit mid.external tid ref.task proc (.killed sig true)).task? tid = some t' at row'
    rw [staged] at row'
    cases row'
    simp [Task.exitWork] at live

/-! ### The exit stages -/

private theorem growsFiles {k v : KernelData} (growth : KernelFrame.Grows k v) :
    v.openFiles = k.openFiles ∧ v.drivers.kvm = k.drivers.kvm := by
  induction growth with
  | refl => exact ⟨rfl,rfl⟩
  | grow _ _ _ _ _ _ prior =>
    obtain ⟨a,b⟩ := prior
    refine ⟨?_,?_⟩ <;> (unfold StackGrowth.grow; split <;> first | exact a | exact b)

private theorem memFiles {k u} (frame : Procs.MemoryFrame k u) : u.openFiles = k.openFiles ∧ u.drivers.kvm = k.drivers.kvm := by
  cases frame
  exact ⟨rfl,rfl⟩

theorem cleanup {k : KernelData} {tid source task work answers cpu r} (old : SoloSite tid source k)
    (cur : k.current = some tid) (row : k.task? tid = some task) (waits : GateWaits k)
    (stage : work.stage = .cleanup) (ran : runOutcome k answers (advanceExit work) cpu = .ok r) :
    r.outcome = .exits ∧ SoloSite tid source r.kernel := by
  obtain ⟨last,body,eq⟩ := Walk.runOutcome_ok ran
  rw [eq]
  unfold advanceExit at body
  apply KernelFrame.stack_retries (Q := fun out u => out = .exits ∧ SoloSite tid source u) _ body
  intro c next out growth ok
  have quiet := growth.quiet
  obtain ⟨status,v,w,frame,_,same⟩ := cleanupRaw (quiet.current.trans cur)
    (by simpa only [KernelData.task?,quiet.tasks] using row) (waits.of_tasks quiet.tasks) stage ok
  obtain ⟨gf,gk⟩ := growsFiles growth
  obtain ⟨mf,mk⟩ := memFiles frame
  refine ⟨status,?_⟩
  rw [same]
  exact old.exiting w (mf.trans gf) (mk.trans gk)

theorem release {k : KernelData} {tid source task work answers cpu r} (old : SoloSite tid source k)
    (cur : k.current = some tid) (row : k.task? tid = some task) (one : k.tasks.toList = [(tid,task)])
    (phase : task.phase = .exiting work) (stage : work.stage = .release)
    (wait : work.wait = none) (files : VM.TerminalFilesQuiet k task.fileTable)
    (ran : runOutcome k answers (advanceExit work) cpu = .ok r) :
    r.outcome = .exits ∧ SoloSite tid source r.kernel := by
  obtain ⟨out,next⟩ := soloRelease cur row one phase stage wait files ran
  refine ⟨out,?_⟩
  rw [next]
  exact old.exiting {work with stage := .notify} rfl rfl

/-! ### The launch -/

private theorem deploymentFiles (lim root sys user nr) :
    (Loader.closeOnExec (Llama2c.deployment lim root sys user nr).inherited).2 =
      (Llama2c.deployment lim root sys user nr).inherited.openFiles := by
  unfold Loader.closeOnExec
  rfl

private theorem deploymentRow (lim root sys user nr) {id f}
    (got : (Llama2c.deployment lim root sys user nr).inherited.openFiles.openFiles.get? id = some f) :
    SiteFileRow soloPorts.source f := by
  change (((∅ : Std.TreeMap OpenFileId OpenFile compare).insert 0 (Llama2c.pipeFile 0 0)).insert 1
    (Llama2c.pipeFile 1 1)).get? id = some f at got
  rw [Std.TreeMap.get?_eq_getElem?] at got
  simp only [Std.TreeMap.getElem?_insert,Std.TreeMap.getElem?_emptyc] at got
  split at got
  · cases got
    exact .inl ⟨1,rfl,fun same => absurd same (by decide)⟩
  · split at got
    · cases got
      refine .inl ⟨0,rfl,fun _ writable => ?_⟩
      revert writable
      decide
    · cases got

/-- Copy of `loadedWith_hostFacts` (`LaunchUnique`). -/
private theorem loadedHostFacts {p : Machine.Platform} {file : Prelude.Bytes.Chunked} {input l s tid}
    (loaded : LoadedWith p file input l s tid) : s.external.hostFacts = l.toHostFacts := by
  obtain ⟨program, choice, _, _, ok⟩ := loaded
  unfold Loader.load at ok
  dsimp only at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl)

theorem atLaunchOf {loaded tid lim root sys user nr body}
    (stand : Llama2c.LaunchFor engineElf loaded tid (Llama2c.deployment lim root sys user nr) lim body sys user
      soloPorts) : SoloSite tid soloPorts.source loaded.external := by
  have noKvm := VM.noKvm_of_loadedWith stand.loaded
  have host := loadedHostFacts stand.loaded
  obtain ⟨task,table,row,tab,listed,_⟩ := stand.descriptorView
  obtain ⟨r,w,fds⟩ := stand.fds
  have input := stand.inputFd
  have output := stand.outputFd
  obtain ⟨exe,choice,_,_,built⟩ := stand.loaded
  obtain ⟨interpreter,eq⟩ := VM.load_eq_build exe _ _ choice _ built
  have opened : loaded.external.openFiles =
      (Loader.closeOnExec (Llama2c.deployment lim root sys user nr).inherited).2 := by
    rw [eq]; rfl
  refine ⟨fun t found live => ?_,fun id f got => ?_,noKvm.vms,fun t found live fd lt => ?_,
    fun _ _ _ => by rw [host]; rfl⟩
  · rw [eq] at found
    have only := VM.build_only exe _ _ choice _ interpreter _ t found
    change (({current := some tid} : KernelData).setTask tid _).task? tid = some t at found
    simp only [task?_setTask,ite_true,Option.some.injEq] at found
    subst t
    exact ⟨rfl,rfl⟩
  · rw [opened,deploymentFiles] at got
    exact deploymentRow _ _ _ _ _ got
  · cases Option.some.inj (row.symm.trans found)
    have entryAt (n : Nat) (e : DescriptorEntry) (m : (n,e) ∈ [((0 : Nat),(⟨r,false⟩ : DescriptorEntry)),(1,⟨w,false⟩),(2,⟨w,false⟩)]) :
        table.descriptors.get? n = some e ∧
          (Loader.closeOnExec (Llama2c.deployment lim root sys user nr).inherited).1.descriptors.get? n = some e := by
      rw [← fds] at m
      have inClosed := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp m
      rw [← listed] at m
      have inTable := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp m
      simp only [Std.TreeMap.get?_eq_getElem?]
      exact ⟨inTable,inClosed⟩
    have kept (n : Nat) (e : DescriptorEntry) (file : OpenFile)
        (closed : (Loader.closeOnExec (Llama2c.deployment lim root sys user nr).inherited).1.descriptors.get? n = some e)
        (hit : keptFile? (Llama2c.deployment lim root sys user nr) n = some file) :
        loaded.external.openFiles.openFiles.get? e.openFileId = some file := by
      rw [opened]
      simp only [keptFile?,closed,Option.bind_eq_bind,Option.bind_some] at hit
      exact hit
    have zero := entryAt 0 ⟨r,false⟩ (by simp)
    have one := entryAt 1 ⟨w,false⟩ (by simp)
    have two := entryAt 2 ⟨w,false⟩ (by simp)
    have stdin := kept 0 _ _ zero.2 input
    have stdout := kept 1 _ _ one.2 output
    rcases (show fd = 0 ∨ fd = 1 ∨ fd = 2 by omega) with rfl | rfl | rfl
    · exact ⟨table,_,_,_,tab,zero.1,stdin,rfl⟩
    · exact ⟨table,_,_,_,tab,one.1,stdout,rfl⟩
    · exact ⟨table,_,_,_,tab,two.1,stdout,rfl⟩

theorem atLaunch {b req weights run loaded} (launch : runqLaunch gateElf b req weights run loaded) :
    SoloSite run.tid soloPorts.source loaded.external :=
  atLaunchOf launch.2.1

end SoloSite

/-! ### The walk -/

/-- Copy of `append_edges` (private in `ProvableZdr.Gate.TraceProofs.DecisionReplay`). -/
private theorem siteAppendEdges {s mid u : KernelState} {xs ys : List Edge}
    (a : AdmittedEdges s xs mid) (b : AdmittedEdges mid ys u) : AdmittedEdges s (xs ++ ys) u := by
  induction xs generalizing s with
  | nil => subst mid; exact b
  | cons e xs ih => exact ⟨a.1,a.2.1,ih a.2.2⟩

/-- Copy of `soloActionsAtLaunch` (private in `SoloProcess`). -/
private theorem siteActionsAtLaunch {loaded tid launch lim body sys user ports}
    (stand : Llama2c.LaunchFor engineElf loaded tid launch lim body sys user ports) :
    Files.defaultActions loaded.external := by
  obtain ⟨exe,choice,_,_,built⟩ := stand.loaded
  obtain ⟨interpreter,eq⟩ := VM.load_eq_build exe _ launch choice tid built
  rw [eq]
  intro id proc found signal
  change ((∅ : Std.TreeMap ProcessId Process).insert tid.toProcessId _)[id]? = some proc at found
  rw [Std.TreeMap.getElem?_insert] at found
  split at found
  · cases found
    exact Files.after_exec_actions launch.keptLimits launch.inherited.ignoredSignals signal
  · contradiction

/-- `SoloSite` along an admitted standalone prefix that has not published its exit. The walk of
`soloRobustAtPrefix`, carrying `SoloSite` next to `SoloFacts`. The pending reply is
`SoloSiteReplies`. -/
theorem soloSiteAtPrefix {b req weights run loaded past s} (replies : SoloSiteReplies)
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixConfined engineElf)
    (history : AdmittedEdges loaded past s) (prior : ∀ e ∈ past, Ladder.exitStatus? e.events = none) :
    SoloSite run.tid soloPorts.source s.external := by
  have stand := launch.2.1
  have psafe : Llama2c.PrefixSafe loaded run.tid soloPorts := safe _ _ _ _ _ _ _ _ stand
  have ordinary : run.tid.toProcessId ≠ .namespaceInit :=
    fun eq => (Nat.ne_of_gt stand.child.1) (congrArg ProcessId.val eq)
  have walk {j} (rest : List Edge) (tail : AdmittedEdges j rest s)
      (noExit : ∀ e ∈ rest, Ladder.exitStatus? e.events = none) {pre}
      (history : AdmittedEdges loaded pre j) (prior : ∀ e ∈ pre, Ladder.exitStatus? e.events = none)
      (held : SoloFacts run.tid j.external ∧ SoloSite run.tid soloPorts.source j.external) :
      SoloSite run.tid soloPorts.source s.external := by
    induction rest generalizing j pre with
    | nil => exact (show j = s from tail) ▸ held.2
    | cons e rest ih =>
      obtain ⟨rfl,step,remaining⟩ := tail
      have allowed := noExit e List.mem_cons_self
      obtain ⟨⟨old,modes,actions⟩,site⟩ := held
      have cut := (extend_solo_prefix history prior []).1
      simp only [Ladder.trace,List.append_nil] at cut
      have clean : NoHiddenCompletions e.before := cut ▸ (ProvableZdr.Gate.LinuxLemmas.prefix_state psafe (pre.map Edge.decision)).completions
      apply ih remaining (fun a m => noExit a (List.mem_cons_of_mem _ m))
        (siteAppendEdges history (show AdmittedEdges e.before [e] e.after from ⟨rfl,step,rfl⟩))
      · intro x member
        rcases List.mem_append.mp member with before | last
        · exact prior x before
        · exact List.mem_singleton.mp last ▸ allowed
      · cases decision : e.decision with
        | network id ev =>
          rw [decision] at step
          exact ⟨⟨old.network step,modes.network step,(Files.MetaKept.nontask (by rfl) step).actions actions⟩,
            site.network step⟩
        | trigger id ans =>
          rw [decision] at step
          exact (site.trigger step).elim
        | externalPipeEnd _ => external_pipe_end
        | reapExternal pid =>
          rw [decision] at step
          exact ⟨⟨old.reap step,modes.reapStep step,(Files.MetaKept.nontask (by rfl) step).actions actions⟩,
            site.reapStep step⟩
        | run i =>
          rw [decision] at step
          obtain ⟨edits,owners⟩ := soloRunEdits stand psafe history prior old actions step allowed
          exact ⟨⟨owners,modes.edits edits,(Files.MetaKept.run actions step).actions actions⟩,
            site.run stand psafe history prior old actions edits step allowed⟩
        | resume id ans =>
          rw [decision,noSoloResume psafe history prior] at step
          contradiction
        | schedule id =>
          rw [decision] at step
          cases atTask : e.before.external.task? id with
          | none => rw [VM.engine_schedule_absent atTask] at step; contradiction
          | some t =>
            cases (old.owner _ _ atTask).1
            rcases (soloSchedule old modes clean step).1 with eq | eq <;> rw [eq]
            · exact ⟨⟨old,modes,actions⟩,site⟩
            · exact ⟨⟨⟨old.owner,old.group⟩,modes,actions⟩,site.of_eq rfl rfl rfl rfl⟩
        | reply ans =>
          rw [decision] at step
          rcases soloReplyCases old modes ordinary clean step allowed with ⟨call,r,found,ran,done_⟩ |
              ⟨t,work,r,sel,row,ex,early,ran,done_⟩
          · have ok := (savedEntryPolicy safe launch history prior call).1
            exact ⟨soloPendingAllowed psafe history prior ⟨old,modes,actions⟩ ordinary call ok ran done_ step allowed,
              replies call r psafe ordinary history prior ⟨old,modes,actions⟩ site ok found ran done_ step allowed⟩
          · refine ⟨soloStageReply psafe history prior old modes actions clean sel row ex early ran done_,?_⟩
            have noWait : work.wait = none := by simpa only [ex,SoloMode] using modes run.tid t row
            have changed : r.outcome = .exits ∧ SoloSite run.tid soloPorts.source r.kernel := by
              rcases early with cleanup | release
              · exact site.cleanup sel row (fun id t e w f b => ((clean id t f).2.1 e w b).elim) cleanup ran
              · exact site.release sel row (old.singleton row) ex release noWait
                  (soloTerminalFiles psafe history prior row) ran
            rw [(completeSyscall_exits changed.1 done_).1]
            exact changed.2
  exact walk past history prior (pre := []) rfl (by simp)
    ⟨⟨.atLaunch stand,.atLaunch stand,siteActionsAtLaunch stand⟩,SoloSite.atLaunch launch⟩

/-! ### Consequences -/

/-- At a pending call on a live admitted standalone prefix, the engine has no pending signal
and no rseq refresh, and the standalone kernel holds no KVM object. -/
theorem soloCallQuietOf {b req weights run loaded past s st e} (replies : SoloSiteReplies)
    (launch : runqLaunch gateElf b req weights run loaded)
    (safe : Llama2c.PrefixConfined engineElf) (hist : AdmittedEdges loaded past s)
    (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none)
    (found : s.external.task? run.tid = some st) (phase : st.phase = .syscall e) :
    st.signalPending = false ∧ st.rseqNotify = false ∧ VM.NoKvm s.external := by
  have site := soloSiteAtPrefix replies launch safe hist live
  have calm := site.calm st found (by simp [Task.exitWork,phase])
  exact ⟨calm.1,calm.2,site.noKvm⟩

/-- The standalone input pipe has no writer on a live admitted prefix. -/
theorem soloInputClosed {b req weights run loaded past s} (replies : SoloSiteReplies)
    (launch : runqLaunch gateElf b req weights run loaded)
    (safe : Llama2c.PrefixConfined engineElf) (hist : AdmittedEdges loaded past s)
    (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none) :
    s.external.pipeHasWriter soloPorts.source = false :=
  (soloSiteAtPrefix replies launch safe hist live).noWriter

/-- Descriptor 1 names the sink for a live task on a live admitted prefix. -/
theorem soloStdout {b req weights run loaded past s t} (replies : SoloSiteReplies)
    (launch : runqLaunch gateElf b req weights run loaded)
    (safe : Llama2c.PrefixConfined engineElf) (hist : AdmittedEdges loaded past s)
    (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none)
    (found : s.external.task? run.tid = some t) (alive : t.exitWork = none) :
    (descriptorFile? s run.tid 1).map OpenFile.target = some (.pipe soloPorts.sink) := by
  have site := soloSiteAtPrefix replies launch safe hist live
  obtain ⟨table,entry,file,p,tab,slot,got,target⟩ := site.stdio t found alive 1 (by decide)
  have psafe : Llama2c.PrefixSafe loaded run.tid soloPorts := safe _ _ _ _ _ _ _ _ launch.2.1
  have cut := (extend_solo_prefix hist live []).1
  simp only [Ladder.trace,List.append_nil] at cut
  have opened := (ProvableZdr.Gate.LinuxLemmas.prefix_state psafe (past.map Edge.decision)).opened
  rw [cut] at opened
  have desc : descriptorFile? s run.tid 1 = some file := by
    simp only [descriptorFile?,found,tab,slot,got,Option.bind_eq_bind,Option.bind_some]
  rw [desc]
  rcases opened 1 file desc with ⟨one,_⟩ | ⟨_,sink⟩ | ⟨kind,_⟩
  · cases one
  · simp [sink]
  · rcases kind with kind | kind <;> rw [target] at kind <;> cases kind

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
