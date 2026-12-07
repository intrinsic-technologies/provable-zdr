import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloCopies
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloAdmitted
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloProcess
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe
import ProvableZdr.Gate.LinuxLemmas.Close

/-! The standalone engine never has robust-list or startup clear-TID cleanup.
The kernel writes `robustHead` only in `set_robust_list` (273), `clone` (a new task, 0) and
`execve` (0). None of these is an allowed engine number. An exit work's `childTidStore` is set
only for a clone that has not started, and the standalone kernel has no clone.

The same walk carries two facts about the standalone kernel while it has a task. It never
queues a child notification, because only `finishProcess` queues one and the live prefix has
not finished the process. And its selection names a present task.

The walk below follows `soloProcessOfHandlers`. Every decision except a pending reply is
handled here, in the style of `SoloModes`. The per-number reply obligation is the named
hypothesis `SoloRobustReplies`, discharged in `Src.SoloRobustReplies` (`soloRobustAtPrefixOf`). -/
namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- Every standalone task has an empty robust list. Its exit work has no pending startup
store of the child TID. -/
def SoloRows (k : KernelData) : Prop :=
  ∀ id t, k.task? id = some t → t.robustHead = 0 ∧ ∀ w, t.exitWork = some w → w.childTidStore = none

/-- While a task is present, no child notification is queued and the selection names a
present task. -/
def SoloIdle (k : KernelData) : Prop :=
  (∃ id t, k.task? id = some t) →
    k.notifyingChild = none ∧ ∀ x, k.current = some x → ∃ t, k.task? x = some t

/-- The standalone frame facts the exit replay reads. -/
structure SoloRobust (k : KernelData) : Prop where
  rows : SoloRows k
  idle : SoloIdle k

/-- The reply obligation: an admitted reply to the engine's pending allowed call keeps
`SoloRobust`. The allowed numbers never write `robustHead` and never queue a notification,
and a staged exit starts from a phase other than `.starting`. -/
def SoloRobustReplies : Prop :=
  ∀ {loaded tid ports pre s ans u es} (call : KernelData.PendingSyscall s.external tid) (r : Syscalls.Result),
    Llama2c.PrefixSafe loaded tid ports → tid.toProcessId ≠ .namespaceInit →
    AdmittedEdges loaded pre s → (∀ e ∈ pre, Ladder.exitStatus? e.events = none) →
    SoloFacts tid s.external → SoloRobust s.external →
    Llama2c.argsOk (Engine.syscallNumber call.entry.context).toNat
      (Engine.syscallArguments call.entry.context) = true →
    s.external.pendingSyscall? tid = some call →
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) ans (Engine.cpuInfo P) = .ok r →
    Engine.completeSyscall P s tid r = .next u es → Engine.step P s (.reply ans) = .next u es →
    Ladder.exitStatus? es = none → SoloRobust u.external

theorem exitWork_iff {t : Task} {w : Task.ExitWork} : t.exitWork = some w ↔ t.phase = .exiting w := by
  cases h : t.phase <;> simp [Task.exitWork,h]

/-! ## The pending notification through kernel primitives -/

namespace SoloNotify

theorem grow (k : KernelData) (id : AddressSpaceId) (start count : Nat)
    (permissions : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    (StackGrowth.grow k id start count permissions kind).notifyingChild = k.notifyingChild := by
  unfold StackGrowth.grow
  split <;> rfl

theorem grows {k u : KernelData} (growth : KernelFrame.Grows k u) : u.notifyingChild = k.notifyingChild :=
  growth.induct_state (A := fun v => v.notifyingChild = k.notifyingChild) rfl
    (fun v _ _ _ _ _ prior => (grow v _ _ _ _ _).trans prior)

theorem fillHoles (k : KernelData) (file indices) : (k.fillHoles file indices).notifyingChild = k.notifyingChild := by
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := fun u : KernelData => u.notifyingChild = k.notifyingChild) _ _ rfl
  intro u ih _ _
  repeat' first | exact ih | split

theorem syncFile (k : KernelData) (file) : (k.syncFile file).notifyingChild = k.notifyingChild := by
  unfold KernelData.syncFile
  dsimp only
  split <;> try rfl
  split <;> exact fillHoles k file _

theorem truncateContents (k : KernelData) (file sz) :
    (k.truncateFileContents file sz).notifyingChild = k.notifyingChild := by
  unfold KernelData.truncateFileContents
  split <;> first | rfl | exact syncFile _ file

theorem truncate (k : KernelData) (file sz c) : (k.truncateFile file sz c).notifyingChild = k.notifyingChild := by
  unfold KernelData.truncateFile
  split <;> first | rfl | exact truncateContents k file sz

private theorem filePage {k u : KernelData} {id page} (copy : k.copyFilePage id page = some u) :
    u.notifyingChild = k.notifyingChild := by
  unfold KernelData.copyFilePage at copy
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copy
  obtain ⟨_, _, pair, _, eq⟩ := copy
  cases pair
  cases eq
  rfl

private theorem filePages (k : KernelData) (id : AddressSpaceId) (addr len : Nat) :
    (k.copyFilePages id addr len).notifyingChild = k.notifyingChild := by
  have go (fuel : Nat) (page : Nat) (u : KernelData) :
      (KernelData.copyFilePages.go id u page fuel).notifyingChild = u.notifyingChild := by
    induction fuel generalizing u page with
    | zero => rfl
    | succ fuel ih =>
      rw [KernelData.copyFilePages.go]
      split <;> try rfl
      split <;> try rfl
      split <;> try rfl
      rw [ih]
      cases cp : u.copyFilePage id page with
      | none => rfl
      | some next => exact filePage cp
  unfold KernelData.copyFilePages
  split <;> first | rfl | apply go

theorem copy {k u : KernelData} {addr bytes} (ok : k.copyToUser addr bytes = some u) :
    u.notifyingChild = k.notifyingChild := by
  unfold KernelData.copyToUser at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
  obtain ⟨t, _, _, _, _, _, rfl⟩ := ok
  exact filePages k t.space addr bytes.length

theorem iovecs {k u : KernelData} {buffers : List LinuxUser.Syscalls.Files.Iovec}
    {bytes : List UInt8} (ok : LinuxUser.Syscalls.Files.writeIovecBytes k buffers bytes = some u) :
    u.notifyingChild = k.notifyingChild := by
  induction buffers generalizing k bytes with
  | nil =>
    simp only [LinuxUser.Syscalls.Files.writeIovecBytes] at ok
    cases ok
    rfl
  | cons buffer rest ih =>
    cases bytes with
    | nil =>
      simp only [LinuxUser.Syscalls.Files.writeIovecBytes] at ok
      cases ok
      rfl
    | cons b bs =>
      simp only [LinuxUser.Syscalls.Files.writeIovecBytes, Option.bind_eq_bind,
        Option.bind_eq_some_iff] at ok
      obtain ⟨mid, copied, tail⟩ := ok
      exact (ih tail).trans (copy copied)

theorem offset {k u : KernelData} (h : u.notifyingChild = k.notifyingChild) (id : OpenFileId) (file : OpenFile) (n : Nat) :
    (u.setOpenFileOffset id file n).notifyingChild = k.notifyingChild := h

private theorem consume (k : KernelData) (id : OpenFileId) :
    (k.consumeEventfdCounter id).2.notifyingChild = k.notifyingChild := by
  unfold KernelData.consumeEventfdCounter
  repeat first | rfl | split

private theorem irq (k : KernelData) (vm : KvmVmId) :
    (k.releaseKvmVmIrqfds vm).notifyingChild = k.notifyingChild := by
  unfold KernelData.releaseKvmVmIrqfds
  split
  · rfl
  · apply List.foldlRecOn (motive := fun u : KernelData => u.notifyingChild = k.notifyingChild) _ _ rfl
    intro u before reg _
    dsimp only
    split <;> exact (consume u reg.openFileId).trans before

private theorem releaseKvm (k : KernelData) (space : AddressSpaceId) («slots» : KvmVmId → Bool) :
    (k.releaseKvm space «slots»).notifyingChild = k.notifyingChild := by
  have files : k.releaseKvmFiles.notifyingChild = k.notifyingChild := by
    unfold KernelData.releaseKvmFiles
    apply List.foldlRecOn (motive := fun u : KernelData => u.notifyingChild = k.notifyingChild) _ _ rfl
    rintro u prior ⟨id,f⟩ _
    dsimp only
    repeat first | exact prior | exact (irq u _).trans prior | split
  unfold KernelData.releaseKvm
  apply List.foldlRecOn (motive := fun u : KernelData => u.notifyingChild = k.notifyingChild) _ _ files
  rintro u prior ⟨id,vm⟩ _
  dsimp only
  split
  · exact prior
  · unfold KernelData.destroyKvmVm
    split <;> first | exact prior | split <;> exact prior

/-- The driver sweep after a returning call. -/
theorem driver {ctx last : Context} {space : AddressSpaceId} {v : Unit}
    (ran : (Driver.releaseUnheld space).run ctx = .ok (v,last)) :
    last.kernel.notifyingChild = ctx.kernel.notifyingChild := by
  unfold Driver.releaseUnheld Kvm.releaseUnheld at ran
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at ran
  simp only [bind,Except.bind] at ran
  split at ran
  · contradiction
  · rename_i pair parsed
    cases ran
    exact releaseKvm ctx.kernel space (fun id => !pair.1.contains id)

private theorem driverFile (k : KernelData) (file) : (k.releaseDriverFile file).notifyingChild = k.notifyingChild := by
  unfold KernelData.releaseDriverFile
  repeat' first | rfl | exact irq k _ | split

private theorem driverRefs (k : KernelData) (file) :
    (k.releaseDriverReferences file).notifyingChild = k.notifyingChild := by
  have irqfd (s : KernelData) : (s.releaseEventfdIrqfd file).notifyingChild = s.notifyingChild := by
    unfold KernelData.releaseEventfdIrqfd
    apply List.foldlRecOn (motive := fun u : KernelData => u.notifyingChild = s.notifyingChild) _ _ rfl
    rintro _ prior ⟨_,_⟩ _; exact prior
  have io (s : KernelData) : (s.releaseEventfdIoeventfds file).notifyingChild = s.notifyingChild := by
    unfold KernelData.releaseEventfdIoeventfds
    apply List.foldlRecOn (motive := fun u : KernelData => u.notifyingChild = s.notifyingChild) _ _ rfl
    rintro _ prior ⟨_,_⟩ _; exact prior
  unfold KernelData.releaseDriverReferences
  repeat' first | rfl | exact (io _).trans (irqfd _) | split

/-- The final release of a description that is not a socket. -/
theorem releasePlain {k u : KernelData} {file : OpenFileId} {es : List Event}
    (plain : ∀ f, k.openFiles.openFiles.get? file = some f → ∀ id, f.target ≠ .socket id)
    (run : k.releaseOpenFileCheckedE file = .ok (u, es)) : u.notifyingChild = k.notifyingChild := by
  obtain ⟨-, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok run
  have released : (LinuxUserProofs.VM.releasedFileResources k file).notifyingChild = k.notifyingChild := by
    unfold LinuxUserProofs.VM.releasedFileResources
    apply Eq.trans _ ((driverRefs _ file).trans (driverFile k file))
    generalize (k.releaseDriverFile file).releaseDriverReferences file = base
    unfold KernelData.dropUnopenedPipes
    dsimp only
    repeat' first | rfl | split
  rw [KernelData.releaseOpenFile_eq]
  split
  · rfl
  · split
    · rename_i id found
      obtain ⟨f, got, target⟩ := Option.map_eq_some_iff.mp found
      cases same : f.target with
      | socket s => exact (plain f got s same).elim
      | _ => simp [same, OpenTarget.testSocket] at target
    all_goals exact released

end SoloNotify

/-! ## Frame lemmas -/

theorem SoloRows.modify {k} (old : SoloRows k) (id : Tid) (f : Task → Task)
    (robust : ∀ t, (f t).robustHead = t.robustHead)
    (store : ∀ t, (∀ w, t.exitWork = some w → w.childTidStore = none) →
      ∀ w, (f t).exitWork = some w → w.childTidStore = none) : SoloRows (k.modifyTask id f) := by
  intro who t row
  rw [task?_modifyTask] at row
  split at row
  · obtain ⟨orig,found,rfl⟩ := Option.map_eq_some_iff.mp row
    obtain ⟨r,s⟩ := old _ _ found
    exact ⟨(robust orig).trans r,store orig s⟩
  · exact old _ _ row

theorem modify_back {k : KernelData} {id x : Tid} {f : Task → Task} {t : Task}
    (row : (k.modifyTask id f).task? x = some t) : ∃ t0, k.task? x = some t0 := by
  rw [task?_modifyTask] at row
  split at row
  · rename_i same
    subst same
    obtain ⟨t0,r,_⟩ := Option.map_eq_some_iff.mp row
    exact ⟨t0,r⟩
  · exact ⟨t,row⟩

theorem modify_fwd {k : KernelData} {id x : Tid} {f : Task → Task} {t : Task}
    (row : k.task? x = some t) : ∃ t', (k.modifyTask id f).task? x = some t' := by
  rw [task?_modifyTask]
  split
  · rename_i same
    subst same
    exact ⟨f t,by rw [row]; rfl⟩
  · exact ⟨t,row⟩

theorem SoloIdle.modify {k} (old : SoloIdle k) (id : Tid) (f : Task → Task) : SoloIdle (k.modifyTask id f) := by
  rintro ⟨x,t,row⟩
  obtain ⟨t0,r0⟩ := modify_back row
  obtain ⟨n,c⟩ := old ⟨x,t0,r0⟩
  refine ⟨n,fun y sel => ?_⟩
  obtain ⟨ty,ry⟩ := c y sel
  exact modify_fwd ry

namespace SoloRobust

/-- A step that keeps or shrinks the rows, keeps the notification and moves the selection
only within the present tasks. -/
theorem of_rows {k u : KernelData} (old : SoloRobust k)
    (rows : ∀ id t, u.task? id = some t → ∃ t0, k.task? id = some t0 ∧ t.robustHead = t0.robustHead ∧
      ∀ w, t.phase = .exiting w → t0.phase = .exiting w)
    (present : ∀ id t0, k.task? id = some t0 → ∃ t, u.task? id = some t)
    (notify : u.notifyingChild = k.notifyingChild)
    (current : ∀ x, u.current = some x → k.current = some x) : SoloRobust u := by
  refine ⟨fun id t row => ?_,fun ⟨id,t,row⟩ => ?_⟩
  · obtain ⟨t0,r0,robust,phase⟩ := rows id t row
    obtain ⟨r,s⟩ := old.rows id t0 r0
    exact ⟨robust.trans r,fun w hit => s w (exitWork_iff.mpr (phase w (exitWork_iff.mp hit)))⟩
  · obtain ⟨t0,r0,_⟩ := rows id t row
    obtain ⟨n,c⟩ := old.idle ⟨id,t0,r0⟩
    refine ⟨notify.trans n,fun x sel => ?_⟩
    obtain ⟨tx,rx⟩ := c x (current x sel)
    exact present x tx rx

theorem of_tables {k u : KernelData} (old : SoloRobust k) (tasks : u.tasks = k.tasks := by rfl)
    (notify : u.notifyingChild = k.notifyingChild := by rfl)
    (current : ∀ x, u.current = some x → k.current = some x := by intro _ h; first | exact h | cases h) :
    SoloRobust u := by
  have task (id) : u.task? id = k.task? id := by simp only [KernelData.task?,tasks]
  exact old.of_rows (fun id t row => ⟨t,(task id) ▸ row,rfl,fun _ h => h⟩)
    (fun id t row => ⟨t,(task id).symm ▸ row⟩) notify current

/-- A quiet step that keeps the pending notification. -/
theorem quiet {k u} (old : SoloRobust k) (q : Quiet k u) (notify : u.notifyingChild = k.notifyingChild) :
    SoloRobust u :=
  old.of_tables q.tasks notify (fun x sel => q.current ▸ sel)

theorem memory {k u} (old : SoloRobust k) (m : Procs.MemoryFrame k u) : SoloRobust u := by
  cases m
  exact old.of_tables

theorem unselect {k} (old : SoloRobust k) : SoloRobust {k with current := none} := old.of_tables

/-- Select a present task. -/
theorem select {k} (old : SoloRobust k) {id t} (row : k.task? id = some t) :
    SoloRobust {k with current := some id} := by
  refine ⟨old.rows,fun _ => ⟨(old.idle ⟨id,t,row⟩).1,fun x sel => ?_⟩⟩
  cases sel
  exact ⟨t,row⟩

theorem modify {k} (old : SoloRobust k) (id : Tid) (f : Task → Task)
    (robust : ∀ t, (f t).robustHead = t.robustHead)
    (store : ∀ t, (∀ w, t.exitWork = some w → w.childTidStore = none) →
      ∀ w, (f t).exitWork = some w → w.childTidStore = none) : SoloRobust (k.modifyTask id f) :=
  ⟨old.rows.modify id f robust store,old.idle.modify id f⟩

/-- A task update that keeps the robust head and the phase. -/
theorem modifySame {k} (old : SoloRobust k) (id : Tid) (f : Task → Task)
    (robust : ∀ t, (f t).robustHead = t.robustHead) (phase : ∀ t, (f t).phase = t.phase) :
    SoloRobust (k.modifyTask id f) :=
  old.modify id f robust (fun t s w hit => s w (by simpa only [Task.exitWork,phase] using hit))

/-- A phase change to anything but exit work. -/
theorem phase {k} (old : SoloRobust k) (id : Tid) (ph : Task.Phase) (notExit : ∀ w, ph ≠ .exiting w) :
    SoloRobust (k.modifyTask id fun t => {t with phase := ph}) :=
  old.modify id _ (fun _ => rfl) (fun _ _ w hit => (notExit w (exitWork_iff.mp hit)).elim)

/-- Replace a present row by a live one with an empty robust list. -/
theorem setLive {k} (old : SoloRobust k) {id t0} (present : k.task? id = some t0) (new : Task)
    (robust : new.robustHead = 0) (notExit : ∀ w, new.phase ≠ .exiting w) : SoloRobust (k.setTask id new) := by
  refine ⟨fun who t row => ?_,fun _ => ?_⟩
  · rw [task?_setTask] at row
    split at row
    · cases row
      exact ⟨robust,fun w hit => (notExit w (exitWork_iff.mp hit)).elim⟩
    · exact old.rows _ _ row
  · obtain ⟨n,c⟩ := old.idle ⟨id,t0,present⟩
    refine ⟨n,fun x sel => ?_⟩
    obtain ⟨tx,rx⟩ := c x sel
    rw [task?_setTask]
    split
    · exact ⟨new,rfl⟩
    · exact ⟨tx,rx⟩

/-- Replace a row by one with the same robust head and phase. -/
theorem setSame {k id t} (old : SoloRobust k) (row : k.task? id = some t) (v : Task)
    (robust : v.robustHead = t.robustHead) (phase : v.phase = t.phase) : SoloRobust (k.setTask id v) := by
  refine old.of_rows (fun who x hit => ?_) (fun who x hit => ?_) rfl (fun _ h => h)
  · rw [task?_setTask] at hit
    split at hit
    · rename_i same
      subst same
      cases hit
      exact ⟨t,row,robust,fun w h => phase ▸ h⟩
    · exact ⟨x,hit,rfl,fun _ h => h⟩
  · rw [task?_setTask]
    split
    · exact ⟨v,rfl⟩
    · exact ⟨x,hit⟩

/-- Stage exit work without a startup store, deselecting the task. -/
theorem exitWork {k} (old : SoloRobust k) (tid : Tid) (w : Task.ExitWork) (store : w.childTidStore = none) :
    SoloRobust {k.modifyTask tid (fun t => {t with phase := .exiting w}) with current := none} :=
  (old.modify tid (fun t => {t with phase := .exiting w}) (fun _ => rfl) (fun _ _ x hit => by
    simp only [Task.exitWork,Option.some.injEq] at hit
    subst x
    exact store)).unselect

theorem empty {k : KernelData} (gone : k.tasks.isEmpty = true) : SoloRobust k := by
  have absent (id) : k.task? id = none := Std.TreeMap.getElem?_of_isEmpty gone
  refine ⟨fun id t row => ?_,fun ⟨id,t,row⟩ => ?_⟩ <;> simp [absent] at row

theorem atLaunch {loaded tid launch lim body sys user ports}
    (stand : Llama2c.LaunchFor engineElf loaded tid launch lim body sys user ports) :
    SoloRobust loaded.external := by
  obtain ⟨exe,choice,_,_,built⟩ := stand.loaded
  obtain ⟨interpreter,eq⟩ := VM.load_eq_build exe _ launch choice tid built
  rw [eq]
  refine ⟨fun id t row => ?_,fun ⟨id,t,row⟩ => ⟨?_,fun x sel => ?_⟩⟩
  · have only := VM.build_only exe _ launch choice tid interpreter id t row
    subst id
    change (({current := some tid} : KernelData).setTask tid _).task? tid = some t at row
    simp only [task?_setTask,ite_true,Option.some.injEq] at row
    subst t
    exact ⟨rfl,fun w hit => by simp [Task.exitWork] at hit⟩
  · rfl
  · have same : x = tid := by
      change some tid = some x at sel
      exact (Option.some.inj sel).symm
    have only := VM.build_only exe _ launch choice tid interpreter id t row
    subst same only
    exact ⟨t,row⟩

/-- `beginThread` stores the child TID only for a task that has not started. Staging the
members keeps the notification, the selection and the set of present tasks. -/
theorem stagedFold {k} (old : SoloRobust k) (modes : SoloModes k) (members : List (Tid × Task))
    (listed : ∀ p ∈ members, k.task? p.1 = some p.2) (status : ExitStatus) (start : KernelData)
    (tasks : start.tasks = k.tasks) (notify : start.notifyingChild = k.notifyingChild)
    (current : start.current = k.current) :
    SoloRobust (members.foldl (fun v (x : Tid × Task) => Syscalls.Exit.beginThread v x.1 x.2 status false) start) := by
  let M : KernelData → Prop := fun v => SoloRows v ∧ v.notifyingChild = k.notifyingChild ∧
    v.current = k.current ∧ (∀ x t, v.task? x = some t → ∃ t0, k.task? x = some t0) ∧
    ∀ x t0, k.task? x = some t0 → ∃ t, v.task? x = some t
  have keep {v} (h : M v) (id : Tid) (f : Task → Task) (robust : ∀ t, (f t).robustHead = t.robustHead)
      (store : ∀ t, (∀ w, t.exitWork = some w → w.childTidStore = none) →
        ∀ w, (f t).exitWork = some w → w.childTidStore = none) : M (v.modifyTask id f) := by
    obtain ⟨rows,notify,current,back,fwd⟩ := h
    refine ⟨rows.modify id f robust store,notify,current,fun x t row => ?_,fun x t0 r0 => ?_⟩
    · obtain ⟨t1,r1⟩ := modify_back row
      exact back x t1 r1
    · obtain ⟨t,r⟩ := fwd x t0 r0
      exact modify_fwd r
  have task (id) : start.task? id = k.task? id := by simp only [KernelData.task?,tasks]
  have folded : M (members.foldl (fun v (x : Tid × Task) => Syscalls.Exit.beginThread v x.1 x.2 status false) start) := by
    apply List.foldlRecOn (motive := M)
    · refine ⟨fun id t row => old.rows id t ((task id) ▸ row),notify,current,
        fun x t row => ⟨t,(task x) ▸ row⟩,fun x t row => ⟨t,(task x).symm ▸ row⟩⟩
    · rintro v prior ⟨id,member⟩ listedIn
      have mode := modes id member (listed _ listedIn)
      have retarget := Procs.retarget_invariant M
        (fun _ _ h => keep h _ _ (fun _ => rfl) (fun _ s => s))
        v id member (~~~member.blockedSignals) prior
      unfold Syscalls.Exit.beginThread
      simp only [Id.run]
      split
      · exact prior
      · repeat' split
        all_goals dsimp only [pure]
        all_goals
          exact (keep retarget id _ (fun _ => rfl) (fun _ _ w hit => by
            simp only [Rseq.clear,Task.exitWork,Option.some.injEq] at hit
            subst w
            first | rfl | simp_all [SoloMode]))
  obtain ⟨rows,notify,current,back,fwd⟩ := folded
  refine ⟨rows,fun ⟨id,t,row⟩ => ?_⟩
  obtain ⟨t0,r0⟩ := back id t row
  obtain ⟨n,c⟩ := old.idle ⟨id,t0,r0⟩
  refine ⟨notify.trans n,fun x sel => ?_⟩
  obtain ⟨tx,rx⟩ := c x (current ▸ sel)
  exact fwd x tx rx

/-- Group staging, which deselects. -/
theorem staged {k} (old : SoloRobust k) (modes : SoloModes k) (pid proc status members)
    (listed : ∀ p ∈ members, k.task? p.1 = some p.2) :
    SoloRobust (VM.startGroupExitMembers k pid proc status members) := by
  unfold VM.startGroupExitMembers
  dsimp only
  refine (old.stagedFold modes members listed _ _ ?_ ?_ ?_).unselect <;> rfl

theorem edits {k u} (old : SoloRobust k) (modes : SoloModes k) (change : KernelFrame.RunEdits k u) :
    SoloRobust u := by
  induction change with
  | @generated k u frame =>
    obtain ⟨b,same | ⟨_,_,_,_,found,_,same⟩⟩ := frame.changes
    · cases same; exact old.of_tables
    · cases same
      have base : SoloRobust {k with backing := b} := old.of_tables
      exact base.setLive found _ (base.rows _ _ found).1 (fun _ => nofun)
  | repair ran =>
    unfold Attempt.repairWrite? at ran
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ran
    obtain ⟨_,_,_,_,_,_,_,_,_,copy,rfl⟩ := ran
    unfold KernelData.copyFilePage at copy
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
    obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copy
    exact SoloRobust.phase old.of_tables _ _ (fun _ => nofun)
  | growth grown =>
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := growStack?_eq_some grown
    exact SoloRobust.phase (old.quiet (Quiet.grow ..) (SoloNotify.grow ..)) _ _ (fun _ => nofun)
  | syscall caller entry =>
    have row := TaskAt.lookup caller.toTaskAt
    exact old.setLive row _ (old.rows _ _ row).1 (fun _ => nofun)
  | @groupExit k pid proc signal found ordinary =>
    apply old.staged modes
    intro p member
    simp only [KernelData.threadsInOrder,List.mem_mergeSort,List.mem_filter] at member
    exact Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member.1
  | trans _ _ a b => exact b (a old modes) (modes.edits (by assumption))

theorem reap {k} (old : SoloRobust k) (pid : ProcessId) : SoloRobust (k.reapProcess pid) := by
  refine old.of_rows (fun id t row => ?_) (fun id t row => ?_) rfl (fun _ h => h)
  · change (k.reapProcess pid).tasks[id]? = some t at row
    simp only [KernelData.reapProcess,Std.TreeMap.getElem?_map] at row
    obtain ⟨before,found,rfl⟩ := Option.map_eq_some_iff.mp row
    refine ⟨before,found,?_⟩
    split
    · split
      · exact ⟨rfl,fun _ h => nomatch h⟩
      · exact ⟨rfl,fun _ h => h⟩
    · exact ⟨rfl,fun _ h => h⟩
  · change ∃ x, (k.reapProcess pid).tasks[id]? = some x
    simp only [KernelData.reapProcess,Std.TreeMap.getElem?_map]
    change k.tasks[id]? = some t at row
    rw [row]
    exact ⟨_,rfl⟩

theorem network {s u id event log} (old : SoloRobust s.external)
    (step : Engine.step P s (.network id event) = .next u log) : SoloRobust u.external := by
  have view := EngineProjection.network_view step
  have tasks := congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.tasks) view
  have notify := congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.notifyingChild) view
  have current := congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.current) view
  change u.external.tasks = s.external.tasks at tasks
  change u.external.notifyingChild = s.external.notifyingChild at notify
  change u.external.current = s.external.current at current
  exact old.of_tables tasks notify (fun x sel => current ▸ sel)

theorem trigger {s u id ans log} (old : SoloRobust s.external)
    (step : Engine.step P s (.trigger id ans) = .next u log) : SoloRobust u.external := by
  rcases VM.engine_trigger_every P s id ans with rejected | ⟨_,_,_,_,_,_,_,accepted,_⟩
  · rw [step] at rejected; contradiction
  · obtain ⟨rfl,_⟩ := Step.Result.next.inj (step.symm.trans accepted)
    exact old.of_tables

theorem reapStep {s u pid log} (old : SoloRobust s.external)
    (step : Engine.step P s (.reapExternal pid) = .next u log) : SoloRobust u.external := by
  simp only [Engine.step] at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  rename_i next reaped
  cases step
  unfold KernelData.reapExternal at reaped
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at reaped
  obtain ⟨_,_,_,_,rfl⟩ := reaped
  exact old.reap pid

theorem memFields {k u} (frame : Procs.MemoryFrame k u) :
    u.tasks = k.tasks ∧ u.notifyingChild = k.notifyingChild ∧ u.current = k.current := by
  cases frame
  exact ⟨rfl,rfl,rfl⟩

/-- The cleanup substages keep the task rows and the notification. A remaining startup store
is consumed, and entering `do_exit` or finishing cleanup keeps the (empty) store of the exit
work. -/
theorem cleanupRows {ctx last : Context} {out tid task clear} {work : Task.ExitWork}
    (current : ctx.kernel.current = some tid) (row : ctx.kernel.task? tid = some task)
    (waits : GateWaits ctx.kernel) (stage : work.stage = .cleanup)
    (ran : (Exit.advance work clear).run ctx = .ok (out,last)) :
    out = .exits ∧ ∃ (v : KernelData) (w : Task.ExitWork), v.tasks = ctx.kernel.tasks ∧
      v.notifyingChild = ctx.kernel.notifyingChild ∧ v.current = ctx.kernel.current ∧
      (work.childTidStore = none → w.childTidStore = none) ∧
      last.kernel = {v.modifyTask tid (fun t => {t with phase := .exiting w}) with current := none} := by
  unfold Exit.advance at ran
  obtain ⟨who,c1,first,rest⟩ := run_bind_ok ran
  obtain ⟨same,selected⟩ := run_getCurrent first
  subst c1
  have whoEq := Option.some.inj (selected.symm.trans current)
  subst who
  obtain ⟨t,c2,read,rest2⟩ := run_bind_ok rest
  obtain ⟨same,present⟩ := run_getCurrentTask read
  subst c2
  have taskEq : t = task := Option.some.inj (present.symm.trans (by simp [KernelData.currentTask?,selected,row]))
  subst t
  have actual := Transfers.run_get_bind rest2
  simp only [stage] at actual
  split at actual
  · obtain ⟨b,mid,stored,finish⟩ := run_bind_ok actual
    obtain ⟨tasks,notify,cur⟩ := memFields (Procs.MemoryFrame.scalar stored)
    cases finish
    exact ⟨rfl,mid.kernel,{work with stage := .cleanup, childTidStore := none},tasks,notify,cur,fun _ => rfl,rfl⟩
  · split at actual
    · cases actual
      let entered := {work with
        stage := .cleanup
        pfExiting := true
        status := ((ctx.kernel.process? task.process).bind (·.groupExit)).getD work.status}
      exact ⟨rfl,ctx.kernel,entered,rfl,rfl,rfl,fun h => h,rfl⟩
    · obtain ⟨_,mid,action,finish⟩ := run_bind_ok actual
      obtain ⟨tasks,notify,cur⟩ := memFields (Procs.MemoryFrame.exitCleanup waits action)
      cases finish
      exact ⟨rfl,mid.kernel,{work with stage := .release},tasks,notify,cur,fun h => h,rfl⟩

theorem cleanup {k : KernelData} {tid task work answers cpu r} (old : SoloRobust k)
    (cur : k.current = some tid) (row : k.task? tid = some task) (waits : GateWaits k)
    (phase : task.phase = .exiting work) (stage : work.stage = .cleanup)
    (ran : runOutcome k answers (advanceExit work) cpu = .ok r) :
    r.outcome = .exits ∧ SoloRobust r.kernel := by
  have store : work.childTidStore = none := (old.rows _ _ row).2 work (by simp [Task.exitWork,phase])
  obtain ⟨last,body,eq⟩ := Walk.runOutcome_ok ran
  rw [eq]
  unfold advanceExit at body
  apply KernelFrame.stack_retries (Q := fun out u => out = .exits ∧ SoloRobust u) _ body
  intro c next out growth ok
  have quiet := growth.quiet
  have grown : SoloRobust c.kernel := old.quiet quiet (SoloNotify.grows growth)
  obtain ⟨status,v,w,tasks,notify,vcur,kept,same⟩ := cleanupRows (quiet.current.trans cur)
    (by simpa only [KernelData.task?,quiet.tasks] using row) (waits.of_tasks quiet.tasks) stage ok
  refine ⟨status,?_⟩
  rw [same]
  exact (grown.of_tables tasks notify (fun x sel => vcur ▸ sel)).exitWork tid w (kept store)

theorem release {k : KernelData} {tid task work answers cpu r} (old : SoloRobust k)
    (cur : k.current = some tid) (row : k.task? tid = some task) (one : k.tasks.toList = [(tid,task)])
    (phase : task.phase = .exiting work) (stage : work.stage = .release)
    (wait : work.wait = none) (files : VM.TerminalFilesQuiet k task.fileTable)
    (ran : runOutcome k answers (advanceExit work) cpu = .ok r) :
    r.outcome = .exits ∧ SoloRobust r.kernel := by
  have store : work.childTidStore = none := (old.rows _ _ row).2 work (by simp [Task.exitWork,phase])
  obtain ⟨out,next⟩ := soloRelease cur row one phase stage wait files ran
  refine ⟨out,?_⟩
  rw [next]
  exact old.exitWork tid {work with stage := .notify} store

end SoloRobust

/-- `SoloRobust` along an admitted standalone prefix that has not published its exit.
The walk of `soloProcessOfHandlers`, carrying `SoloRobust` next to `SoloFacts`. Every decision
but a pending reply is proved here; the pending reply is `SoloRobustReplies`. -/
theorem soloRobustAtPrefix {b req weights run loaded past s} (replies : SoloRobustReplies)
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixConfined engineElf)
    (history : AdmittedEdges loaded past s) (prior : ∀ e ∈ past, Ladder.exitStatus? e.events = none) :
    SoloRobust s.external := by
  have stand := launch.2.1
  have psafe : Llama2c.PrefixSafe loaded run.tid soloPorts := safe _ _ _ _ _ _ _ _ stand
  have ordinary : run.tid.toProcessId ≠ .namespaceInit :=
    fun eq => (Nat.ne_of_gt stand.child.1) (congrArg ProcessId.val eq)
  have walk {j} (rest : List Edge) (tail : AdmittedEdges j rest s)
      (noExit : ∀ e ∈ rest, Ladder.exitStatus? e.events = none) {pre}
      (history : AdmittedEdges loaded pre j) (prior : ∀ e ∈ pre, Ladder.exitStatus? e.events = none)
      (held : SoloFacts run.tid j.external ∧ SoloRobust j.external) : SoloRobust s.external := by
    induction rest generalizing j pre with
    | nil => exact (show j = s from tail) ▸ held.2
    | cons e rest ih =>
      obtain ⟨rfl,step,remaining⟩ := tail
      have allowed := noExit e List.mem_cons_self
      obtain ⟨⟨old,modes,actions⟩,robust⟩ := held
      have cut := (extend_solo_prefix history prior []).1
      simp only [Ladder.trace,List.append_nil] at cut
      have clean : NoHiddenCompletions e.before := cut ▸ (ProvableZdr.Gate.LinuxLemmas.prefix_state psafe (pre.map Edge.decision)).completions
      apply ih remaining (fun a m => noExit a (List.mem_cons_of_mem _ m))
        (Src.Copies.append_edges
          history (show AdmittedEdges e.before [e] e.after from ⟨rfl,step,rfl⟩))
      · intro x member
        rcases List.mem_append.mp member with before | last
        · exact prior x before
        · exact List.mem_singleton.mp last ▸ allowed
      · cases decision : e.decision with
        | network id ev =>
          rw [decision] at step
          exact ⟨⟨old.network step,modes.network step,(Files.MetaKept.nontask (by rfl) step).actions actions⟩,
            robust.network step⟩
        | trigger id ans =>
          rw [decision] at step
          exact ⟨⟨old.trigger step,modes.trigger step,(Files.MetaKept.nontask (by rfl) step).actions actions⟩,
            robust.trigger step⟩
        | externalPipeEnd _ => external_pipe_end
        | reapExternal pid =>
          rw [decision] at step
          exact ⟨⟨old.reap step,modes.reapStep step,(Files.MetaKept.nontask (by rfl) step).actions actions⟩,
            robust.reapStep step⟩
        | run i =>
          rw [decision] at step
          obtain ⟨edits,owners⟩ := soloRunEdits stand psafe history prior old actions step allowed
          exact ⟨⟨owners,modes.edits edits,(Files.MetaKept.run actions step).actions actions⟩,
            robust.edits modes edits⟩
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
            · exact ⟨⟨old,modes,actions⟩,robust⟩
            · exact ⟨⟨⟨old.owner,old.group⟩,modes,actions⟩,robust.select atTask⟩
        | reply ans =>
          rw [decision] at step
          rcases soloReplyCases old modes ordinary clean step allowed with ⟨call,r,found,ran,done_⟩ |
              ⟨t,work,r,sel,row,ex,early,ran,done_⟩
          · have ok := (pending_at_prefix stand history prior call).1
            exact ⟨soloPendingAllowed psafe history prior ⟨old,modes,actions⟩ ordinary call ok ran done_ step allowed,
              replies call r psafe ordinary history prior ⟨old,modes,actions⟩ robust ok found ran done_ step allowed⟩
          · refine ⟨soloStageReply psafe history prior old modes actions clean sel row ex early ran done_,?_⟩
            have noWait : work.wait = none := by simpa only [ex,SoloMode] using modes run.tid t row
            have changed : r.outcome = .exits ∧ SoloRobust r.kernel := by
              rcases early with cleanup | release
              · exact robust.cleanup sel row (fun id t e w f b => ((clean id t f).2.1 e w b).elim) ex cleanup ran
              · exact robust.release sel row (old.singleton row) ex release noWait
                  (soloTerminalFiles psafe history prior row) ran
            rw [(completeSyscall_exits changed.1 done_).1]
            exact changed.2
  exact walk past history prior (pre := []) rfl (by simp)
    ⟨⟨.atLaunch stand,.atLaunch stand,
      Src.Copies.soloActionsAtLaunch stand⟩,SoloRobust.atLaunch stand⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
