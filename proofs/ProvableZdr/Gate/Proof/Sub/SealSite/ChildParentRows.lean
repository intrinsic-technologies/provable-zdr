import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentBodyRows
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.SwitchContexts

namespace ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate.ParentRows
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Extra Extra.ChildTrack
open Sub.ChildExecPath KernelFrame Walk Procs KfFields
open Files.WriteActions (KernelKeeps)

/-- A Walk.task switch and a parent kernel handler can preserve either the full setup
operands or just the reporter's saved context and entry. Both inspect the same phases. -/
structure Observations where
  context : Machine.ThreadContext → Prop
  entry : SyscallEntry → Prop
  interrupted : SyscallEntry → Syscalls.Errno → Prop

def Observations.phase (obs : Observations) : Task.Phase → Prop
  | .parked ctx | .starting ctx _ => obs.context ctx
  | .blocked e _ | .syscall e => obs.entry e
  | .interrupted e code => obs.interrupted e code
  | _ => True

def Rows (obs : Observations) (tid : Tid) (k : KernelData) : Prop :=
  ∀ t, k.task? tid = some t → obs.phase t.phase

def Rows.atFrame {obs tid k u} (rows : Rows obs tid k) (frame : PhaseFrame k u) : Rows obs tid u := by
  intro t hit
  cases alive : t.exitWork with
  | none =>
    obtain ⟨prev,was,ph⟩ := frame _ _ hit alive
    exact ph ▸ rows _ was
  | some work => cases ph : t.phase <;> simp [Task.exitWork,ph] at alive <;> trivial

theorem Rows.tables {obs tid k u} (old : Rows obs tid k) (tasks : u.tasks = k.tasks) :
    Rows obs tid u := old.atFrame (PhaseFrame.tables tasks)

theorem Rows.set {obs tid k id} (old : Rows obs tid k) (t : Task) (whenHere : id = tid → obs.phase t.phase) :
    Rows obs tid (k.setTask id t) := by
  intro b hit
  rw [task?_setTask] at hit
  split at hit
  · rename_i eq; cases hit; exact whenHere eq
  · exact old _ hit

theorem Rows.reap {s tid k} (old : Rows s tid k) (pid : ProcessId) :
    Rows s tid (k.reapProcess pid) := by
  intro t hit
  simp only [KernelData.reapProcess,KernelData.task?,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map] at hit
  obtain ⟨b,was,rfl⟩ := Option.map_eq_some_iff.mp hit
  have prior := old b (by simpa only [KernelData.task?,Std.TreeMap.get?_eq_getElem?] using was)
  split <;> first | exact prior | skip
  rename_i entry target address usage phase
  rw [phase] at prior
  split <;> first | exact prior | simpa only [phase] using prior

/-- While the parent runs a kernel body, it may relinquish the CPU.
Only the selected Walk.task can be replaced by a blocking or returning operation. -/
structure OffCPU (s : Observations) (tid : Tid) (k : KernelData) : Prop where
  rows : Rows s tid k
  away : k.current ≠ some tid

namespace OffCPU
theorem tables {s tid k u} (h : OffCPU s tid k) (tasks : u.tasks = k.tasks := by rfl)
    (current : u.current = k.current := by rfl) : OffCPU s tid u :=
  ⟨h.rows.tables tasks, current ▸ h.away⟩

theorem selected {s tid k i} (h : OffCPU s tid k) (sel : k.current = some i) (a : Task) :
    OffCPU s tid (k.setTask i a) :=
  ⟨h.rows.set _ (fun eq => (h.away (eq ▸ sel)).elim),h.away⟩

instance (s : Observations) (tid : Tid) : KfFields.RetryWalk.BodyProperty (OffCPU s tid) where
  tables h tasks _ _ _ _ _ _ current := h.tables tasks current
  task h _ _ _ _ selected := h.selected selected _
  stores h edit := by cases Procs.MemoryFrame.of_stores edit; exact h.tables
  queue id info h := ⟨h.rows.atFrame (PhaseFrame.modify _ id (fun t => {t with pendingSignals := t.pendingSignals ++ [info]}) (fun _ _ => rfl)),h.away⟩
  fatal pid proc status members h := ⟨h.rows.atFrame (PhaseFrame.groupExit _ pid proc status members),nofun⟩
  reap pid _ _ h := ⟨h.rows.reap pid,h.away⟩
  grow upper h := by unfold StackGrowth.grow; split <;> exact h.tables

variable {base : Observations} {tid : Tid}
local notation "F" => OffCPU base tid

instance (s : Observations) (t : Tid) : FileIO.RegularEdits (OffCPU s t) where
  tables h tasks _ current _ := h.tables tasks current
  sync {k} file h := h.tables (Handlers.syncFile k file).tasks (Handlers.syncFile k file).current

theorem memory {k u} (h : F k) (edit : MemoryFrame k u) : F u := by cases edit; exact h.tables

theorem grow {k} (old : F k) (id a n perm kind) : F (StackGrowth.grow k id a n perm kind) := by
  unfold StackGrowth.grow; split <;> exact old.tables

theorem growing {α} {op : SysM α} (body : KernelKeeps F op) : KernelKeeps F (growingStacks op) :=
  fun old ran => Installs.retry_fields (P := F) (Q := F) (fun _ _ _ _ _ _ h => grow h ..) body old ran

theorem changing (f : Task → Task) : KernelKeeps F (modifyCurrentTask f) := by
  intro c last v h ran
  obtain ⟨id,t,selected,_,eq⟩ := run_modifyCurrentTask ran
  exact eq ▸ h.selected selected (f t)

theorem block (w : Wait) : KernelKeeps F (Syscalls.block w) := by
  intro c last v h ran
  obtain ⟨_,id,t,e,selected,_,_,eq⟩ := Contracts.Attempt.block_run_frame ran
  exact eq ▸ h.selected selected {t with phase := .blocked e w}

theorem dispatch {k nr raw answers cpu r op} (which : catalog.lookup nr = some op)
    (body : ∀ {mid out}, (op raw).run ⟨k,answers,[],none,cpu⟩ = .ok (out,mid) → Rows base tid mid.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : Rows base tid r.kernel :=
  (dispatch_rel (R := Rows base tid) (post := fun _ => True) which
    (fun h => ⟨body h,trivial⟩) (fun rows quiet => rows.tables quiet.tasks) ran).1

theorem returning {k nr raw answers cpu r f} (h : F k) (which : catalog.lookup nr = some (Handler.returning f))
    (body : KernelKeeps F (f raw)) (ran : Syscalls.execute k nr raw answers cpu = .ok r) :
    Rows base tid r.kernel := by
  obtain ⟨_,last,_,_,one,_,sweep,eq⟩ := Files.dispatch_return which ran
  rw [eq]
  exact (body h one).rows.tables (Files.driver_tasks sweep)

theorem growing_state {k : KernelData} {α} {op : SysM α} (keeps : RetryWalk.Keeps F op)
    (start : RetryWalk.State F k) {ctx last out} (init : ctx.kernel = k)
    (ran : (growingStacks op).run ctx = .ok (out,last)) : F last.kernel := by
  apply stack_retries (Q := fun _ u => F u) _ ran
  intro c next out g body
  have raised := g.induct_state (A := RetryWalk.State F) (init ▸ start) (by
    intro mid id a n m upper prev
    have next := prev.1.grow id a n m.permissions m.kind
    unfold StackGrowth.grow at next ⊢
    split at next <;> rename_i eq <;> simp only [eq,ite_true] <;>
      exact ⟨next,⟨prev.2.1.root,prev.2.1.init,prev.2.1.actions⟩,⟨prev.2.2.1.files,prev.2.2.1.vms⟩,prev.2.2.2⟩)
  exact (keeps raised body).1

theorem kill {k u : KernelData} {group who} (h : F k) (changed : Contracts.Sink.ChildKillEffect k group who u) : F u := by
  have wake {a : KernelData} (before : F a) (id : Tid) :
      F (a.modifyTask id fun t => {t with sharedSignalWake := true}) :=
    ⟨before.rows.atFrame (PhaseFrame.modify _ id (fun t => {t with sharedSignalWake := true}) (fun _ _ => rfl)),before.away⟩
  have woke : F (k.wakeForSignal group who Signal.SIGKILL).1 := by
    unfold KernelData.wakeForSignal
    dsimp only
    split <;> try exact h
    split
    · exact wake h _
    · split <;> try exact h
      exact wake (h.tables (u := k.modifyProcess _ _)) _
  cases changed with
  | unchanged => exact h
  | queued | committed => exact woke.tables

end OffCPU
end ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate.ParentRows
