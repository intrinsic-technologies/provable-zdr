import ProvableZdr.Gate.Proof.Sub.KfFields.LimitRows
import ProvableZdr.Gate.Proof.Sub.KfFields.LimitTransfers

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame Walk Procs
open Files.WriteActions (KernelKeeps)

private theorem dispatch {pid k nr raw answers cpu r op} (which : catalog.lookup nr = some op)
    (body : ∀ {mid out}, (op raw).run ⟨k,answers,[],none,cpu⟩ = .ok (out,mid) → Back pid k mid.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : Back pid k r.kernel :=
  (dispatch_rel (R := Back pid k) (post := fun _ => True) which (fun step => ⟨body step,trivial⟩)
    (fun old q => old.trans (.tables q.processes)) ran).1

private theorem socketWait {pid : ProcessId} {k : KernelData} {α} {op : SysM α} (sockets : OnlyVsockSockets k)
    (ready : Files.DeliveryReady k) (free : VM.NoKvm k) (keeps : RetryWalk.Keeps (Back pid k) op)
    {ctx last out} (init : ctx.kernel = k) (ran : (growingStacks op).run ctx = .ok (out,last)) : Back pid k last.kernel := by
  apply stack_retries (Q := fun _ u => Back pid k u) _ ran
  intro c next out g body
  have start : RetryWalk.State (Back pid k) ctx.kernel := by rw [init]; exact ⟨Back.refl pid k,ready,free,sockets⟩
  have raised : RetryWalk.State (Back pid k) c.kernel := g.induct_state start fun _ id a n m hit prev => by
    have later := RetryWalk.BodyEdits.grow (F := Back pid k) hit prev.1
    unfold StackGrowth.grow at later ⊢
    split at later <;> rename_i eq <;> simp only [eq,ite_true] <;>
      exact ⟨later,⟨prev.2.1.root,prev.2.1.init,prev.2.1.actions⟩,⟨prev.2.2.1.files,prev.2.2.1.vms⟩,prev.2.2.2⟩
  exact (keeps raised body).1

private theorem wait {pid k} (raw : RawArguments) : RetryWalk.Keeps (Back pid k) (Wait4.execute raw) := by
  unfold Wait4.execute
  repeat' (try dsimp only) <;> (try simp only [pure_bind]) <;> first
    | with_reducible exact TaskRetry.doWait _ _ _ _
    | with_reducible apply KernelKeeps.ret (base := RetryWalk.State (Back pid k))
    | with_reducible apply KernelKeeps.stop (base := RetryWalk.State (Back pid k))
    | with_reducible refine KernelKeeps.seq (KernelKeeps.stop _) (fun _ => ?_)
    | split

private theorem connect {pid k} (args : Socket.Connect.Arguments) : RetryWalk.Keeps (Back pid k) (Socket.Connect.execute args) := by
  intro c last out held ran
  apply ConnectCall.body_preserves (S := RetryWalk.State (Back pid k)) (Q := fun _ u => RetryWalk.State (Back pid k) u)
    (fun _ {_} h => h) _ (fun _ => TaskRetry.block _) args ⟨held,held.2.2.2⟩ ran
  intro id st ctx last v h op
  have sock := Files.PreservesProtocols.setState id st h.2.2.2 op
  cases op; exact TaskRetry.bodyTables h (sock := sock)


private theorem kill {k u : KernelData} {group tid} (pid : ProcessId) (effect : Contracts.Sink.ChildKillEffect k group tid u) :
    Back pid k u := by
  have wake : Back pid k (k.wakeForSignal group tid Signal.SIGKILL).1 := by
    unfold KernelData.wakeForSignal
    dsimp only
    split <;> try exact Back.refl pid k
    split
    · exact .tables rfl
    · split <;> try exact Back.refl pid k
      rename_i chosen t selected
      exact Back.trans (.stored (.modifyGroup k group (fun p => {p with signalTarget := some chosen}) (fun _ => rfl))) (.tables rfl)
  have queued (q : List Signal.Info) := wake.trans (Back.stored (.modifyGroup _ group
    (fun p => {p with sharedPending := q}) (fun _ => rfl)))
  cases effect with
  | unchanged => exact Back.refl pid k
  | queued q _ => exact queued q
  | committed q => exact (queued q).trans (.stored (.modifyGroup _ group
      (fun p => {p with groupExit := some (.killed Signal.SIGKILL false)}) (fun _ => rfl)))

private theorem sleep {pid k ctx last out raw} (init : ctx.kernel = k)
    (run : (growingStacks (Time.Nanosleep.execute raw)).run ctx = .ok (out,last)) : Back pid k last.kernel := by
  have body : KernelKeeps (Back pid k) (Time.Nanosleep.execute raw) := by
    refine Files.NanosleepReturn.body_preserves _ ?_ ?_ (fun old _ => old)
    · intro w before after value old ran
      obtain ⟨_,_,_,_,_,_,_,eq⟩ := Contracts.Attempt.block_run_frame ran
      rw [eq]; exact old
    · intro before after value old ran
      obtain ⟨_,_,_,_,eq⟩ := run_modifyCurrentTask ran
      rw [eq]; exact old
  exact Installs.retry_fields (P := Back pid k) (Q := Back pid k)
    (fun _ _ _ _ _ _ h => by unfold StackGrowth.grow; split <;> exact h) body (init ▸ Back.refl pid k) run

/-- The parent can allocate a new group at fork. For the init group that allocation is always at
a distinct key. For other groups the caller can supply the lookup frame at the fork site. -/
theorem parent {h s w answers r} (pid : ProcessId) (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (fork : Engine.syscallNumber call.entry.context = 57 → Back pid s.external r.kernel) :
    Back pid s.external r.kernel := by
  obtain ⟨_,found,pending⟩ := pendingSyscall_lookup call
  obtain ⟨_,_,regs⟩ := mi.pid1Ctx.pending found pending
  have allowed := regs.1.allowed
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
  rcases allowed with n | n | n | n | n | n | n | n | n | n | n | n | n | n | n | n
  all_goals first | exact .tables (ordinary_groups mi call (by rw [n]; decide) ran)
                  | exact transfer pid mi call (by rw [n]; decide) ran
                  | skip
  · rw [BitVec.eq_of_toNat_eq (y := 42#64) n] at ran
    exact dispatch (op := fun a => growingStacks (Socket.Connect.execute (.decode a))) rfl
      (fun body => socketWait mi.sockets ready mi.pid1.noKvm (connect _) rfl body) ran
  · exact fork (BitVec.eq_of_toNat_eq n)
  · rw [BitVec.eq_of_toNat_eq (y := 61#64) n] at ran
    exact dispatch (op := fun a => growingStacks (Wait4.execute a)) rfl
      (fun body => socketWait mi.sockets ready mi.pid1.noKvm (wait _) rfl body) ran
  · have nr := BitVec.eq_of_toNat_eq (y := 62#64) n
    exact dispatch (op := Kill.execute) rfl (fun body => by
      obtain ⟨_,_,effect⟩ := KillCall.handlerEffect inv call nr body
      exact kill pid effect) (nr ▸ ran)
  · exact clock pid ((BitVec.eq_of_toNat_eq (y := 228#64) n) ▸ ran)
  · rw [BitVec.eq_of_toNat_eq (y := 230#64) n] at ran
    exact dispatch (op := fun a => growingStacks (Time.Nanosleep.execute (.decode a))) rfl (sleep rfl) ran

theorem parent_init {h s w answers r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Back .namespaceInit s.external r.kernel :=
  parent _ inv mi call ran fun nr _ later => (ForkRows.pending mi call nr ran).1.initGroup ▸ later

end ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
