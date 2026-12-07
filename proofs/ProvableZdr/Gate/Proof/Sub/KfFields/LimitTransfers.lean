import ProvableZdr.Gate.Proof.Sub.KfFields.LimitFrames
import ProvableZdr.Gate.Proof.Sub.KfFields.TaskIODispatch
import ProvableZdr.Gate.Proof.Machine.ProcessClock

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame Walk Procs
open Files.WriteActions (KernelKeeps)
open Files.WriteActions.KernelKeeps

private instance (pid : ProcessId) (base : KernelData) : TaskIO.Edits (Back pid base) where
  tables old _ _ _ _ groups := old.trans (.tables groups)
  sync {k} id old := old.trans (.tables (Handlers.syncFile k id).processes)

theorem transfer {s : KernelState} {tid answers r} (pid : ProcessId) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Back pid s.external r.kernel := TaskIO.dispatch mi (Back.refl pid s.external) call member ran

private theorem clockBody (pid : ProcessId) (base : KernelData) (args : Time.ClockGettime.Arguments) :
    KernelKeeps (Back pid base) (Time.ClockGettime.execute args) := by
  let S := Back pid base
  have readTime (c : Clock) : KernelKeeps S (Time.readTime c) := by
    intro ctx last value prior ran
    obtain ⟨time,eq⟩ := Contracts.Sink.read_time_kernel ran
    rw [eq]
    exact prior
  have memory {a b : KernelData} (h : S a) (m : MemoryFrame a b) : S b := by cases m; exact h
  have write (addr bytes full) : KernelKeeps S (writeUserBytes addr bytes full) := by
    intro ctx last value prior ran
    exact memory prior (.write ran)
  have clockRead (id : Nat) : KernelKeeps S
      ((privconst% LinuxUser.Syscalls.Time.ClockGettime LinuxUser.Syscalls.Time.ClockGettime.readClock) id) :=
    fun h ran => (privconst% ProvableZdr.Gate.Proof.Machine.ProcessClock ProvableZdr.Gate.Proof.Procs.read_clock) id ran ▸ h
  have sampling (v : Option Nat) : KernelKeeps S (modifyCurrentTask fun t => {t with processCpuSample := v}) := by
    intro c last x h ran
    obtain ⟨_,_,_,_,eq⟩ := run_modifyCurrentTask ran
    rw [eq]; exact h
  have account (id : ProcessId) (f : Process → Process) (limits : ∀ p, (f p).limits = p.limits) :
      KernelKeeps S (modifyKernel fun k => k.modifyProcess id f) := by
    rintro _ _ _ h ⟨⟩
    exact h.trans (.stored (.modifyGroup _ id f limits))
  -- lean-x86: the reading is `Choice.read`, an optional leading `EINVAL`, then `readTime`.
  have choice (c : Clock) : KernelKeeps S (Time.ClockGettime.Choice.read c) := by
    have discardAnswer : KernelKeeps S (discard readAnswer : SysM PUnit) := by
      rintro ⟨u,answers,events,failed,cpu⟩ _ _ prior ran
      cases answers <;> cases ran; exact prior
    unfold Time.ClockGettime.Choice.read readLeadingError?
    repeat' first
      | with_reducible apply readTime
      | with_reducible exact Files.WriteActions.KernelKeeps.peekError
      | exact discardAnswer
      | ((try dsimp only) <;> first
        | with_reducible exact getState
        | with_reducible exact answer
        | with_reducible apply KernelKeeps.ret (base := Back pid base)
        | with_reducible apply KernelKeeps.stop (base := Back pid base)
        | with_reducible apply branch
        | with_reducible refine seq ?_ (fun _ => ?_)
        | split)
  unfold Time.ClockGettime.execute
  repeat' first
    | with_reducible apply readTime
    | with_reducible apply clockRead
    | with_reducible apply choice
    | with_reducible apply write
    | with_reducible exact sampling _
    | with_reducible exact account _ _ (fun _ => rfl)
    | ((try dsimp only) <;> first
      | with_reducible exact task
      | with_reducible exact process
      | with_reducible exact getState
      | with_reducible exact answer
      | with_reducible exact KernelKeeps.ret (base := Back pid base) _
      | with_reducible exact KernelKeeps.stop (base := Back pid base) _
      | with_reducible apply branch
      | with_reducible refine seq ?_ (fun _ => ?_)
      | split)

theorem clock {k raw answers cpu r} (pid : ProcessId)
    (ran : Syscalls.execute k 228 raw answers cpu = .ok r) : Back pid k r.kernel := by
  obtain ⟨_,last,_,_,body,_,sweep,eq⟩ := Files.dispatch_return
    (show catalog.lookup 228 = some (Handler.returning fun raw => growingStacks (Time.ClockGettime.execute (.decode raw))) from rfl) ran
  have kept := Installs.retry_fields (P := Back pid k) (Q := Back pid k)
    (fun kernel id a n perm kind old => by unfold StackGrowth.grow; split <;> exact old)
    (clockBody pid k _) (Back.refl pid k) body
  rw [eq]
  exact kept.trans (.tables (Files.driver_processes sweep))

end ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
