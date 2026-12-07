import ProvableZdr.Gate.Proof.Machine.KernelFrame.LimitChange
import ProvableZdr.Gate.Proof.Files.WriteBufferChecks
import LinuxUserProofs.VM.GrowingStacks

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls
open Files.WriteActions.KernelKeeps

set_option maxHeartbeats 1000000 in
/-- With a null output pointer prlimit never calls storePair. Only the
selected process's requested resource limit can change. -/
theorem limit_null_body {Φ : KernelData → Prop}
    (update : ∀ (k : KernelData) pid resource (limit : ResourceLimit), Φ k →
      Φ (k.modifyProcess pid fun p => {p with limits := p.limits.insert resource limit}))
    (args : Prlimit64.Arguments) (zero : args.oldLimit = 0) :
    Files.WriteActions.KernelKeeps Φ (Prlimit64.execute args) := by
  unfold Prlimit64.execute
  simp only [zero,beq_self_eq_true,ite_true]
  repeat' first
    | (apply (privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.LimitChange
        ProvableZdr.Gate.Proof.KernelFrame.return_effect); first | assumption | apply update; assumption)
    | with_reducible exact (privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.LimitChange
        ProvableZdr.Gate.Proof.KernelFrame.reads) (KernelFrame.prlimit_choice_reads ..)
    | with_reducible refine (privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.LimitChange
        ProvableZdr.Gate.Proof.KernelFrame.inspect) _ (fun _ saved => ?_)
    | (try dsimp only) <;> first
      | with_reducible exact task
      | with_reducible exact process
      | with_reducible exact current
      | with_reducible exact (privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.LimitChange
          ProvableZdr.Gate.Proof.KernelFrame.reads) Walk.Reads.space
      | with_reducible apply required
      | with_reducible apply access
      | with_reducible apply ret
      | with_reducible apply stop
      | with_reducible apply branch
      | with_reducible refine seq ?_ (fun _ => ?_)
      | split

private theorem unsupported_no_growth {α} : Files.NoGrowth (throw .unsupported : SysM α) :=
  fun _ _ _ _ _ bad => by cases bad

local macro "limit_packet" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Files.NoGrowth.answer
  | exact Files.NoGrowth.get
  | exact unsupported_no_growth
  | with_reducible apply Files.NoGrowth.pure
  | with_reducible apply Files.NoGrowth.gap
  | with_reducible apply Files.NoGrowth.invariant
  | with_reducible exact Files.NoGrowth.invalid
  | with_reducible exact Files.NoGrowth.missing
  | with_reducible apply Files.NoGrowth.branch
  | with_reducible refine Files.NoGrowth.dependent (fun _ => ?_) (fun _ => ?_)
  | with_reducible refine Files.NoGrowth.bind ?_ (fun _ => ?_)
  | split)

/-- lean-x86: `Prlimit64.Choice.read` is public. -/
private theorem choice_no_growth (args target newRead) : Files.NoGrowth
    (Prlimit64.Choice.read args target newRead) := by
  unfold Prlimit64.Choice.read
  repeat' limit_packet

private theorem effect_no_growth (e : LinuxUser.Syscalls.Effect) : Files.NoGrowth (applyEffect e) :=
  fun _ _ _ _ _ bad => by cases bad

set_option maxHeartbeats 1200000 in
theorem limit_no_retry {k : KernelData} (args : Prlimit64.Arguments) (zero : args.oldLimit = 0)
    (readable : args.newLimit ≠ 0 → VM.AccessOk k .read args.newLimit.toNat Prlimit64.pairSize) :
    Files.WriteBufferChecks.NoRetry k (Prlimit64.execute args) := by
  unfold Prlimit64.execute
  simp only [zero,beq_self_eq_true,ite_true]
  by_cases active : (args.newLimit != 0) = true
  all_goals first
  | rw [ite_eq_left active]
    refine (privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks ProvableZdr.Gate.Proof.Files.WriteBufferChecks.finish) ?_ (fun _ => ?_)
    exact (privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks ProvableZdr.Gate.Proof.Files.WriteBufferChecks.bounded_read)
        (readable (by simpa using active))
  | rw [ite_eq_right active]
    apply (privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks ProvableZdr.Gate.Proof.Files.WriteBufferChecks.lift)
  all_goals
    have space : Files.NoGrowth getAddressSpace := by unfold getAddressSpace Stop.currentSpaceMissing; repeat' limit_packet
    have proc : Files.NoGrowth getProcess := by unfold getProcess; repeat' limit_packet
    have cur : Files.NoGrowth getCurrent := by unfold getCurrent; repeat' limit_packet
    repeat' first
      | with_reducible exact space
      | with_reducible exact proc
      | with_reducible exact cur
      | with_reducible exact (privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks ProvableZdr.Gate.Proof.Files.WriteBufferChecks.current_task)
      | with_reducible apply (privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks ProvableZdr.Gate.Proof.Files.WriteBufferChecks.system_fact)
      | with_reducible apply choice_no_growth
      | with_reducible apply effect_no_growth
      | limit_packet

/-- Recover the first successful execution of the handler from its stack
retry wrapper using the input range which the measured release passes. -/
theorem limit_first_pass {k : KernelData} (args : Prlimit64.Arguments) (zero : args.oldLimit = 0)
    (readable : args.newLimit ≠ 0 → VM.AccessOk k .read args.newLimit.toNat Prlimit64.pairSize)
    {ctx last : Context} (atKernel : ctx.kernel = k) {v : BitVec 64}
    (run : (growingStacks (Prlimit64.execute args)).run ctx = .ok (v,last)) :
    ∃ mid, (Prlimit64.execute args).run {ctx with failedGrowths := some []} = .ok (v,mid) ∧ last.kernel = mid.kernel := by
  cases ran : (Prlimit64.execute args).run {ctx with failedGrowths := some []} with
  | error stop =>
    have blocked (space start count rest) : stop ≠ .input (.grewStack space start count rest) := by
      rintro rfl
      exact limit_no_retry args zero readable {ctx with failedGrowths := some []} atKernel _ _ _ _ ran
    rw [VM.growingStacks_run_error _ _ _ ran blocked] at run
    cases run
  | ok result =>
    obtain ⟨n,mid⟩ := result
    rw [VM.growingStacks_run_ok _ _ _ _ ran] at run
    cases run
    exact ⟨mid,rfl,rfl⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
