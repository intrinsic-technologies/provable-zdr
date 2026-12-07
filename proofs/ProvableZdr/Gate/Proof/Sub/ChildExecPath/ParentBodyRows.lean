import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentTaskRows
import ProvableZdr.Gate.Proof.Sub.KfFields.ParentHost

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentTaskRows
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame Walk Procs KfFields
open Files.WriteActions (KernelKeeps)

variable {base : KernelState} {tid : Tid}
local notation "F" => ParentTaskRows base tid

instance (s : KernelState) (t : Tid) : FileIO.RegularEdits (ParentTaskRows s t) where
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
    (body : ∀ {mid out}, (op raw).run ⟨k,answers,[],none,cpu⟩ = .ok (out,mid) → StoredRows base tid mid.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : StoredRows base tid r.kernel :=
  (dispatch_rel (R := StoredRows base tid) (post := fun _ => True) which
    (fun h => ⟨body h,trivial⟩) (fun rows quiet => rows.tables quiet.tasks) ran).1

theorem returning {k nr raw answers cpu r f} (h : F k) (which : catalog.lookup nr = some (Handler.returning f))
    (body : KernelKeeps F (f raw)) (ran : Syscalls.execute k nr raw answers cpu = .ok r) :
    StoredRows base tid r.kernel := by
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

section WaitBodies
variable {G : KernelData → Prop} [RetryWalk.BodyProperty G]

theorem wait (raw : RawArguments) : RetryWalk.Keeps G (Wait4.execute raw) := by
  unfold Wait4.execute
  repeat' (try dsimp only) <;> (try simp only [pure_bind]) <;> first
    | with_reducible exact RetryWalk.doWait _ _ _ _
    | with_reducible apply KernelKeeps.ret (base := RetryWalk.State G)
    | with_reducible apply KernelKeeps.stop (base := RetryWalk.State G)
    | with_reducible refine KernelKeeps.seq (KernelKeeps.stop _) (fun _ => ?_)
    | split

theorem connect (args : Socket.Connect.Arguments) : RetryWalk.Keeps G (Socket.Connect.execute args) := by
  intro c last out held ran
  apply ConnectCall.body_preserves (S := RetryWalk.State G) (Q := fun _ u => RetryWalk.State G u)
    (fun _ {_} h => h) _ (fun _ => RetryWalk.block _) args ⟨held,held.2.2.2⟩ ran
  intro id st ctx last v h op
  have sock := Files.PreservesProtocols.setState id st h.2.2.2 op
  cases op; exact RetryWalk.bodyTables h (sock := sock)

end WaitBodies

theorem kill {k u : KernelData} {group who} (h : F k) (changed : Contracts.Sink.ChildKillEffect k group who u) : F u := by
  have wake {a : KernelData} (before : F a) (id : Tid) :
      F (a.modifyTask id fun t => {t with sharedSignalWake := true}) :=
    ⟨(PhaseFrame.modify _ id (fun t => {t with sharedSignalWake := true}) (fun _ _ => rfl)).stored before.rows,before.away⟩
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

end ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentTaskRows
