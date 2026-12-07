import ProvableZdr.Gate.Proof.Sub.KfFields.CredentialWait
import ProvableZdr.Gate.Proof.Sub.KfFields.CredentialRows
import ProvableZdr.Gate.Proof.Sub.KfFields.TaskIODispatch
import ProvableZdr.Gate.Proof.Machine.ProcessConnect
import ProvableZdr.Gate.Proof.Machine.ProcessKill
import ProvableZdr.Gate.Proof.Files.NanosleepReturn

namespace ProvableZdr.Gate.Proof.Sub.KfFields.Pid1Credentials
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame LinuxUser.Syscalls Walk Procs
open Files.WriteActions (KernelKeeps)

private instance (q : Tid) (base : KernelData) : FileIO.RegularEdits (KeptAt q base) where
  tables old rows _ _ _ := Eq.trans (of_tasks_at q rows) old
  sync {k} file old := Eq.trans (of_tasks_at q (Handlers.syncFile k file).tasks) old

theorem ioAt (q : Tid) {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    KeptAt q s.external r.kernel := TaskIO.dispatch (F := KeptAt q s.external) mi rfl call member ran

theorem dispatchAt (q : Tid) {k nr raw answers cpu r op} (which : catalog.lookup nr = some op)
    (body : ∀ {mid out}, (op raw).run ⟨k,answers,[],none,cpu⟩ = .ok (out,mid) → KeptAt q k mid.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : KeptAt q k r.kernel :=
  (dispatch_rel (R := KeptAt q k) (post := fun _ => True) which (fun step => ⟨body step,trivial⟩)
    (fun old kept => Eq.trans (of_tasks_at q kept.tasks) old) ran).1

private theorem socketWait {q : Tid} {k : KernelData} {α} {op : SysM α} (sockets : OnlyVsockSockets k)
    (ready : Files.DeliveryReady k) (free : VM.NoKvm k) (keeps : RetryWalk.Keeps (KeptAt q k) op)
    {ctx last out} (init : ctx.kernel = k) (ran : (growingStacks op).run ctx = .ok (out,last)) : KeptAt q k last.kernel := by
  apply stack_retries (Q := fun _ u => KeptAt q k u) _ ran
  intro c next out g body
  have start : RetryWalk.State (KeptAt q k) ctx.kernel := by rw [init]; exact ⟨rfl,ready,free,sockets⟩
  have raised : RetryWalk.State (KeptAt q k) c.kernel := g.induct_state start fun _ id a n m hit prev => by
    have later := RetryWalk.BodyEdits.grow (F := KeptAt q k) hit prev.1
    unfold StackGrowth.grow at later ⊢
    split at later <;> rename_i eq <;> simp only [eq,ite_true] <;>
      exact ⟨later,⟨prev.2.1.root,prev.2.1.init,prev.2.1.actions⟩,⟨prev.2.2.1.files,prev.2.2.1.vms⟩,prev.2.2.2⟩
  exact (keeps raised body).1

private theorem wait {q : Tid} {k} (raw : RawArguments) : RetryWalk.Keeps (KeptAt q k) (Wait4.execute raw) := by
  unfold Wait4.execute
  repeat' (try dsimp only) <;> (try simp only [pure_bind]) <;> first
    | with_reducible exact TaskRetry.doWait _ _ _ _
    | with_reducible apply KernelKeeps.ret (base := RetryWalk.State (KeptAt q k))
    | with_reducible apply KernelKeeps.stop (base := RetryWalk.State (KeptAt q k))
    | with_reducible refine KernelKeeps.seq (KernelKeeps.stop _) (fun _ => ?_)
    | split

private theorem connect {q : Tid} {k} (args : Socket.Connect.Arguments) : RetryWalk.Keeps (KeptAt q k) (Socket.Connect.execute args) := by
  intro c last out held ran
  apply ConnectCall.body_preserves (S := RetryWalk.State (KeptAt q k)) (Q := fun _ u => RetryWalk.State (KeptAt q k) u)
    (fun _ {_} h => h) _ (fun _ => TaskRetry.block _) args ⟨held,held.2.2.2⟩ ran
  intro id st ctx last v h op
  have sock := Files.PreservesProtocols.setState id st h.2.2.2 op
  cases op; exact TaskRetry.bodyTables h (sock := sock)


private theorem kill {q : Tid} {k u : KernelData} {group tid} (changed : Contracts.Sink.ChildKillEffect k group tid u) : KeptAt q k u := by
  have wake : KeptAt q k (k.wakeForSignal group tid Signal.SIGKILL).1 := by
    unfold KernelData.wakeForSignal
    repeat' first | rfl | exact modifiedAt q _ _ _ (fun _ => rfl) | split | dsimp only [Id.run]
  cases changed <;> first | rfl | exact wake

theorem parentAt (q : Tid) {h s w answers r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1)
    (fork : Engine.syscallNumber call.entry.context = 57 → KeptAt q s.external r.kernel)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : KeptAt q s.external r.kernel := by
  let raw := Engine.syscallArguments call.entry.context
  obtain ⟨_,found,pending⟩ := pendingSyscall_lookup call
  obtain ⟨_,_,regs⟩ := mi.pid1Ctx.pending found pending
  have allowed := regs.1.allowed
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
  rcases allowed with n | n | n | n | n | n | n | n | n | n | n | n | n | n | n | n
  all_goals first | exact ordinaryAt q mi call (by rw [n]; decide) ran | exact ioAt q mi call (by rw [n]; decide) ran | skip
  · rw [BitVec.eq_of_toNat_eq (y := 42#64) n] at ran
    exact dispatchAt q (op := fun a => growingStacks (Socket.Connect.execute (.decode a))) rfl
      (fun body => socketWait mi.sockets ready mi.pid1.noKvm (connect _) rfl body) ran
  · exact fork (BitVec.eq_of_toNat_eq n)
  · rw [BitVec.eq_of_toNat_eq (y := 61#64) n] at ran
    exact dispatchAt q (op := fun a => growingStacks (Wait4.execute a)) rfl
      (fun body => socketWait mi.sockets ready mi.pid1.noKvm (wait _) rfl body) ran
  · have nr := BitVec.eq_of_toNat_eq (y := 62#64) n
    exact dispatchAt q (op := Kill.execute) rfl (fun body => by
      obtain ⟨_,_,effect⟩ := KillCall.handlerEffect inv call nr body
      exact kill effect) (nr ▸ ran)
  · rw [BitVec.eq_of_toNat_eq (y := 230#64) n] at ran
    apply dispatchAt q (op := fun a => growingStacks (Time.Nanosleep.execute (.decode a))) rfl _ ran
    intro mid out action
    refine socketWait mi.sockets ready mi.pid1.noKvm ?_ rfl action
    refine Files.NanosleepReturn.body_preserves (S := RetryWalk.State (KeptAt q s.external)) _ TaskRetry.block ?_ ?_
    rotate_left
    · exact fun prev _ => ⟨prev.1,⟨prev.2.1.root,prev.2.1.init,prev.2.1.actions⟩,
        ⟨prev.2.2.1.files,prev.2.2.1.vms⟩,prev.2.2.2⟩
    intro c last v prev run
    obtain ⟨_,_,_,row,eq⟩ := run_modifyCurrentTask run
    rw [eq]
    refine ⟨Eq.trans (setAt q row rfl) prev.1,⟨prev.2.1.root,?_,prev.2.1.actions⟩,
      ⟨prev.2.2.1.files,prev.2.2.1.vms⟩,prev.2.2.2⟩
    rw [task?_setTask]
    split
    · rename_i eq
      subst_vars
      simpa only [row,Option.map_some] using prev.2.1.init
    · exact prev.2.1.init

theorem io {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Kept s.external r.kernel :=
  ioAt pid1 mi call member ran

/-- A fork clears the caller's `PF_NPROC_EXCEEDED` flag (lean-x86), so PID 1's credentials are
kept across its own syscalls while that flag is clear (`clear`, which holds for `initCred`). -/
theorem parent {h s w answers r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1)
    (clear : ∀ t, s.external.task? pid1 = some t → t.credentials.processLimitFlag = .clear)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : Kept s.external r.kernel :=
  parentAt pid1 inv mi call (fun nr => congrArg (Option.map Task.credentials)
    ((ForkRows.pending mi call nr ran).1.pid1_clear clear)) ran

end ProvableZdr.Gate.Proof.Sub.KfFields.Pid1Credentials
