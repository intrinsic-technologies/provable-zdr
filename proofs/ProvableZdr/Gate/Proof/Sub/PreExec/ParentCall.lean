import ProvableZdr.Gate.Proof.Sub.PreExec.ParentRetry
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentBodyRows

namespace ProvableZdr.Gate.Proof.Sub.PreExec.PeerRegisters
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame Walk Procs Extra Extra.ChildTrack ChildExecPath KfFields
open Files.WriteActions (KernelKeeps)

namespace Away
variable {base : KernelState} {tid : Tid}
local notation "F" => Away base tid

instance (s : KernelState) (t : Tid) : FileIO.RegularEdits (Away s t) where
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
    (fun h => ⟨body h,trivial⟩) (fun rows quiet => PeerRegisters.tables rows quiet.tasks) ran).1

theorem returning {k nr raw answers cpu r f} (h : F k) (which : catalog.lookup nr = some (Handler.returning f))
    (body : KernelKeeps F (f raw)) (ran : Syscalls.execute k nr raw answers cpu = .ok r) :
    Rows base tid r.kernel := by
  obtain ⟨_,last,_,_,one,_,sweep,eq⟩ := Files.dispatch_return which ran
  rw [eq]
  exact PeerRegisters.tables (body h one).rows (Files.driver_tasks sweep)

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
    ⟨of_phases before.rows (PhaseFrame.modify _ id (fun t => {t with sharedSignalWake := true}) (fun _ _ => rfl)),before.off⟩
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

end Away

/-- Lift the PID-1 handler census to restorable peer registers. The open-fork
case is incompatible with the recorded live child at this source edge. -/
theorem parent_call : ParentCallStored := by
  intro h s w tid answers r inv src live other old call ran
  let F := Away s tid
  let raw := Engine.syscallArguments call.entry.context
  have mi := src.machine
  have init : F s.external := ⟨old,fun eq => other (Option.some.inj (eq.symm.trans call.selected))⟩
  have start : RetryWalk.State F s.external :=
    ⟨init,Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions,mi.pid1.noKvm,mi.sockets⟩
  obtain ⟨cur,found,phase⟩ := pendingSyscall_lookup call
  obtain ⟨_,_,regs⟩ := mi.pid1Ctx.pending found phase
  have allowed := regs.1.allowed
  simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
  rcases allowed with n|n|n|n|n|n|n|n|n|n|n|n|n|n|n|n
  · exact (FileIO.dispatch mi init call (by rw [n]; decide) ran).rows
  · exact (FileIO.dispatch mi init call (by rw [n]; decide) ran).rows
  · exact tables old (Files.open_dispatch_task_contexts ((BitVec.eq_of_toNat_eq (y := 2#64) n) ▸ ran)).1
  · exact tables old (Files.close_dispatch_tables mi.sockets ((BitVec.eq_of_toNat_eq (y := 3#64) n) ▸ ran)).2.1
  · rw [BitVec.eq_of_toNat_eq (y := 9#64) n] at ran
    exact Away.returning init (f := fun a => Memory.Mmap.execute (.decode a)) rfl
      (MmapCall.body_preserves (S := F) Away.memory
        (fun h file => h.tables (Handlers.syncFile _ file).tasks (Handlers.syncFile _ file).current) _) ran
  · have nr := BitVec.eq_of_toNat_eq (y := 16#64) n
    apply Away.dispatch (op := fun raw => growingStacks (Ioctl.execute (.decode raw))) rfl _ (nr ▸ ran)
    intro last out body
    exact (ioctl_body_preserves (S := F) _ (fun _ _ _ _ _ _ h => h.grow ..)
      Away.memory (fun _ h => h.tables) init (KernelFrame.ioctlSite mi call nr) body).1.rows
  · rw [(pause_kernel call ((BitVec.eq_of_toNat_eq (y := 34#64) n) ▸ ran)).1]
    exact (init.selected cur _).rows
  · rw [BitVec.eq_of_toNat_eq (y := 41#64) n] at ran
    exact Away.returning init (f := fun a => Socket.Create.execute (.decode a)) rfl
      (Installs.socket_preserves_at F (fun _ _ _ h _ => h.tables) (fun _ _ _ _ _ _ _ h _ => h.tables) _) ran
  · rw [BitVec.eq_of_toNat_eq (y := 42#64) n] at ran
    exact Away.dispatch (op := fun a => growingStacks (Socket.Connect.execute (.decode a))) rfl
      (fun body => (Away.growing_state (ParentTaskRows.connect _) start rfl body).rows) ran
  · cases live.symm.trans (empty_at_pending_fork inv mi src.extra.transfers src.prefixMachine call (BitVec.eq_of_toNat_eq n))
  · rw [BitVec.eq_of_toNat_eq (y := 61#64) n] at ran
    exact Away.dispatch (op := fun a => growingStacks (Wait4.execute a)) rfl
      (fun body => (Away.growing_state (ParentTaskRows.wait _) start rfl body).rows) ran
  · have nr := BitVec.eq_of_toNat_eq (y := 62#64) n
    apply Away.dispatch (op := Kill.execute) rfl _ (nr ▸ ran)
    intro last out body
    obtain ⟨_,_,effect⟩ := KillCall.handlerEffect inv call nr body
    exact (init.kill effect).rows
  · rw [BitVec.eq_of_toNat_eq (y := 228#64) n] at ran
    exact Away.returning init (f := fun a => growingStacks (Time.ClockGettime.execute (.decode a))) rfl
      (Away.growing (clock_body_preserves _ Away.memory (fun _ _ h _ _ => h.tables)
        (fun _ => Away.changing _))) ran
  · rw [BitVec.eq_of_toNat_eq (y := 230#64) n] at ran
    exact Away.dispatch (op := fun a => growingStacks (Time.Nanosleep.execute (.decode a))) rfl
      (fun body => (Away.growing (Files.NanosleepReturn.body_preserves _ Away.block
        (Away.changing _) (fun h _ => h.tables)) init body).rows) ran
  · rw [BitVec.eq_of_toNat_eq (y := 293#64) n] at ran
    exact Away.returning init (f := fun a => growingStacks (Pipe.create a.arg1 (a.arg2.setWidth 32))) rfl
      (Away.growing (pipe_body_preserves (S := F) (owns := fun _ => True) _ _ (fun _ _ => trivial)
        (fun _ _ _ {_ _ _} h body => h.memory (MemoryFrame.write body))
        (fun _ _ _ _ _ _ _ _ _ h body => by cases body; exact h.tables)
        (fun _ _ _ _ h body => by cases body; exact h.tables))) ran
  · rw [BitVec.eq_of_toNat_eq (y := 318#64) n] at ran
    exact Away.returning init (f := fun a => growingStacks (Getrandom.execute (.decode a))) rfl
      (Away.growing (random_body_preserves Away.memory (fun h => h.tables) _)) ran

end ProvableZdr.Gate.Proof.Sub.PreExec.PeerRegisters
