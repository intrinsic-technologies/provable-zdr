import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhaseBody
import ProvableZdr.Gate.Proof.Sub.KfFields.FileIODispatch
import ProvableZdr.Gate.Proof.Machine.ProcessConnect
import ProvableZdr.Gate.Proof.Files.NanosleepReturn

namespace ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame LinuxUser.Syscalls Walk Procs
open Files.WriteActions (KernelKeeps)

private instance {id owner} : FileIO.RegularEdits (Body id owner) where
  tables old tasks _ cur _ := old.tables tasks cur
  sync {k} file old := old.tables (Handlers.syncFile k file).tasks (Handlers.syncFile k file).current

private theorem beginBody {k id} (sel : k.current = some id) (peers : Peers id k) : Body id none k :=
  ⟨fun _ on => Option.some.inj (sel.symm.trans on), peers⟩

theorem transfers {s : KernelState} {tid r answers} (mi : MachineInv s) (old : Peers tid s.external)
    (call : KernelData.PendingSyscall s.external tid) (member : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : Peers tid r.kernel :=
  (FileIO.dispatch mi (beginBody call.selected old) call member ran).others

private theorem growing_dispatch {k nr raw answers cpu r tid} {op : RawArguments → SysM Outcome} (old : RetryWalk.State (Body tid none) k)
    (which : catalog.lookup nr = some (fun raw => growingStacks (op raw)))
    (keeps : RetryWalk.Keeps (Body tid none) (op raw))
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : Peers tid r.kernel := by
  apply (dispatch_rel (R := Body tid none) (post := fun _ => True) which _
    (fun old q => old.tables q.tasks q.current) ran).1.others
  intro mid out body
  refine ⟨?_, trivial⟩
  apply stack_retries (Q := fun _ u => Body tid none u) _ body
  intro c next out g one
  have raised : RetryWalk.State (Body tid none) c.kernel := g.induct_state old fun _ id a n m hit prev => by
    have later := RetryWalk.BodyProperty.grow (F := Body tid none) hit prev.1
    unfold StackGrowth.grow at later ⊢
    split at later <;> rename_i eq <;> simp only [eq,ite_true] <;>
      exact ⟨later, ⟨prev.2.1.root, prev.2.1.init, prev.2.1.actions⟩, ⟨prev.2.2.1.files, prev.2.2.1.vms⟩, prev.2.2.2⟩
  exact (keeps raised one).1

private theorem wait {tid} (raw : RawArguments) : RetryWalk.Keeps (Body tid none) (Wait4.execute raw) := by
  unfold Wait4.execute
  repeat' (try dsimp only) <;> (try simp only [pure_bind]) <;> first
    | with_reducible exact RetryWalk.doWait _ _ _ _
    | with_reducible apply KernelKeeps.ret (base := RetryWalk.State (Body tid none))
    | with_reducible apply KernelKeeps.stop (base := RetryWalk.State (Body tid none))
    | with_reducible refine KernelKeeps.seq (KernelKeeps.stop _) (fun _ => ?_)
    | split

private theorem connect {tid} (args : Socket.Connect.Arguments) : RetryWalk.Keeps (Body tid none) (Socket.Connect.execute args) := by
  intro c last out held ran
  apply ConnectCall.body_preserves (S := RetryWalk.State (Body tid none)) (Q := fun _ u => RetryWalk.State (Body tid none) u)
    (fun _ {_} h => h) _ (fun _ => RetryWalk.block _) args ⟨held,held.2.2.2⟩ ran
  intro id st ctx last v h op
  have sock := Files.PreservesProtocols.setState id st h.2.2.2 op
  cases op; exact RetryWalk.bodyTables h (sock := sock)


theorem waits {s : KernelState} {tid r answers} (mi : MachineInv s) (old : Peers tid s.external)
    (call : KernelData.PendingSyscall s.external tid) (member : (Engine.syscallNumber call.entry.context).toNat ∈ [42,61,230])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : Peers tid r.kernel := by
  have start : RetryWalk.State (Body tid none) s.external :=
    ⟨beginBody call.selected old, Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions, mi.pid1.noKvm, mi.sockets⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with n | n | n
  · rw [BitVec.eq_of_toNat_eq (y := 42#64) n] at ran
    exact growing_dispatch (op := fun a => Socket.Connect.execute (.decode a)) start rfl (connect _) ran
  · rw [BitVec.eq_of_toNat_eq (y := 61#64) n] at ran
    exact growing_dispatch (op := Wait4.execute) start rfl (wait _) ran
  · rw [BitVec.eq_of_toNat_eq (y := 230#64) n] at ran
    apply growing_dispatch (op := fun a => Time.Nanosleep.execute (.decode a)) start rfl _ ran
    refine Files.NanosleepReturn.body_preserves (S := RetryWalk.State (Body tid none)) _ RetryWalk.block ?_ ?_
    rotate_left
    · exact fun prev _ => ⟨prev.1.tables rfl rfl, ⟨prev.2.1.root, prev.2.1.init, prev.2.1.actions⟩,
        ⟨prev.2.2.1.files, prev.2.2.1.vms⟩, prev.2.2.2⟩
    intro c last v prev run
    obtain ⟨i, t, sel, row, eq⟩ := run_modifyCurrentTask run
    rw [eq]
    obtain rfl := prev.1.selected i sel
    refine ⟨prev.1.set _, ⟨prev.2.1.root, ?_, prev.2.1.actions⟩, ⟨prev.2.2.1.files, prev.2.2.1.vms⟩, prev.2.2.2⟩
    rw [task?_setTask]
    split
    · subst_vars
      simpa only [row, Option.map_some] using prev.2.1.init
    · exact prev.2.1.init

end ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
