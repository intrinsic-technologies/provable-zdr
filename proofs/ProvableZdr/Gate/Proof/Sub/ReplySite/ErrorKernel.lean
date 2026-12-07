import ProvableZdr.Gate.Proof.Sub.ReplySite.Saved
import ProvableZdr.Gate.Proof.Sub.SealSite.SleepResult
import ProvableZdr.Gate.Contracts.Wire.AttestRequestMemory
import ProvableZdr.Gate.Contracts.Cleanup.ReturnValue
import LinuxUserProofs.VM.Iovec

namespace ProvableZdr.Gate.Proof.Sub.ReplySite
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Contracts.Wire

/-- The release timespec lies inside one resident BSS page, so an input-copy
fault can return an errno but cannot grow a stack. -/
private theorem release_no_growth {h s w answers cpu} {args : RawArguments} (inv : Invariant installed h s w)
    (current : s.external.current = some pid1) (clock : args.arg1 = 1)
    (absolute : args.arg2 = 1) (ptr : args.arg3 = 0x44bfb0) :
    ∀ sid start count rest,
      (Time.Nanosleep.execute (.decode args)).run ⟨s.external, answers, [], some [], cpu⟩ ≠
        .error (.input (.grewStack sid start count rest)) := by
  obtain ⟨sp, base, full⟩ := bss_scalar_page (a := 0x44bfb0) (n := 16)
    inv.endpoint.refined.machine.images (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨task, found, _⟩ := inv.endpoint.pid1Process.task
  have vm : s.external.space? task.space = some sp := (inv.endpoint.refined.machine.images.taskSpace task found) ▸ base
  have space : s.external.currentSpace? = some sp := by
    simp [KernelData.currentSpace?, KernelData.currentTask?, current, found, vm]
  intro sid start count rest bad
  unfold Time.Nanosleep.execute Time.Nanosleep.Arguments.decode at bad
  rw [clock, absolute, ptr] at bad
  change ((pure (some Clock.monotonic) : SysM _) >>= _).run _ = _ at bad
  simp only [pure_bind, readUserTimeSpec, StateT.run_bind] at bad
  rcases VM.readUserBytes_answers (growths := some []) (cpu := cpu) s.external sp 0x44bfb0 16 answers
      space (VM.AccessOk.of_full space full) with ⟨err, stopped, read⟩ | ⟨xs, _, read⟩ | ⟨xs, bs, _, read⟩
  · rw [read] at bad
    rcases stopped with rfl | rfl <;> cases bad
  · rw [read] at bad
    cases bad
  · rw [read] at bad
    let stamp : TimeSpec := ⟨BitVec.ofNat 64 (littleEndianAt bs 0 8), littleEndianAt bs 8 8⟩
    change ((if (decide (stamp.seconds.toInt < 0) || !stamp.valid) then pure (.returns Errno.EINVAL.result)
      else do
        modifyCurrentTask fun task => {task with restartBlock := none}
        block (.sleep {deadline := ⟨.monotonic, stamp.toKtime⟩, slack := 0, remainder := none})) :
      SysM Outcome).run ⟨s.external, xs, [], some [], cpu⟩ = _ at bad
    split at bad
    · cases bad
    · have safe (wait : Wait) : Files.NoGrowth (do
          modifyCurrentTask fun task => {task with restartBlock := none}
          block wait) := by
        unfold block getSyscallEntry modifyCurrentTask getCurrentTask getCurrent
        repeat' (try dsimp only) <;> first
          | with_reducible apply Files.NoGrowth.pure
          | with_reducible exact Files.NoGrowth.get
          | with_reducible apply Files.NoGrowth.branch
          | with_reducible refine Files.NoGrowth.bind ?_ (fun _ => ?_)
          | (rintro _ _ _ _ _ ⟨⟩; done)
          | split
      exact safe _ _ _ _ _ _ bad

/-- A returned clock_nanosleep at the release pointer leaves the dispatch kernel intact. -/
theorem error_dispatch_kernel {h s w answers cpu r v} {args : RawArguments} (inv : Invariant installed h s w)
    (current : s.external.current = some pid1) (clock : args.arg1 = 1)
    (absolute : args.arg2 = 1) (ptr : args.arg3 = 0x44bfb0)
    (ran : Syscalls.execute s.external 230 args answers cpu = .ok r) (returned : r.outcome = .returns v) :
    r.kernel = s.external := by
  have route : catalog.lookup 230 = some (fun raw => growingStacks (Time.Nanosleep.execute (.decode raw))) := rfl
  obtain ⟨mid, inner, _, _, release⟩ := Cleanup.OpenEvents.dispatch_outcome_release route ran
  rw [returned] at inner
  have same : mid.kernel = s.external := by
    unfold growingStacks at inner
    conv at inner => lhs; whnf
    split at inner
    · rename_i sid start count rest grew
      exact (release_no_growth inv current clock absolute ptr sid start count rest grew).elim
    · rename_i out after body
      cases inner
      exact (privconst% ProvableZdr.Gate.Proof.Machine.Extra.SleepReturn
        ProvableZdr.Gate.Proof.Extra.KernelStop.sleep_return_kernel) _ body
    · contradiction
  exact (release (same ▸ inv.endpoint.noKvm)).trans same

end ProvableZdr.Gate.Proof.Sub.ReplySite
