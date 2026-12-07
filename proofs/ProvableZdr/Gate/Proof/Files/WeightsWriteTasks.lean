import ProvableZdr.Gate.Proof.Files.WeightsSignals
import ProvableZdr.Gate.Proof.Files.WeightsDispatch

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- Every permitted boot starts PID 1 with the default file-size disposition,
including boots with a finite limit. -/
theorem weights_boot_signal_actions {b s} (loaded : sBoot installed gateElf b = some s) :
    ∀ p, s.external.process? .namespaceInit = some p → p.signalActions.isEmpty = true := by
  unfold sBoot at loaded
  rw [Qemu.read_image] at loaded
  obtain ⟨⟨p,found,empty,_⟩,_⟩ := Cleanup.loadInit_signal_state
    (p := P) (exe := Qemu.image) (argv := b.arguments) (envp := b.environmentOptions) (choice := b.choice) loaded
  intro other present
  cases Option.some.inj (present.symm.trans found)
  exact empty

private theorem body {k : KernelData} {f : OpenFile} (args : Write.Arguments) {ctx last : Context} {out}
    (target : f.target = .file 7) (desc : WriteDescription ctx.kernel args.descriptor.toNat f)
    (same : writeSignalView ctx.kernel = writeSignalView k)
    (drops : ∀ c : Context, writeSignalView c.kernel = writeSignalView k →
      SendSignal.sendFileSizeSignal c = .ok ((),c))
    (ran : (Write.execute args).run ctx = .ok (out,last)) :
    ∃ value, out = .returns value ∧ writeSignalView last.kernel = writeSignalView k := by
  let base := fun u => writeSignalView u = writeSignalView k
  have signal : WriteActions.KernelKeeps base SendSignal.sendFileSizeSignal := by
    intro before after result prior step
    rw [show SendSignal.sendFileSizeSignal.run before = .ok ((),before) from drops before prior] at step
    cases step
    exact prior
  apply WriteActions.descriptor_kernel_result (pre := base) (post := fun _ => base) args (fun _ _ h => h) _ same ran
  intro table present d number
  have file : d.openFile.target = .file 7 := (desc table present d number) ▸ target
  refine ⟨⟨_,file⟩,fun space => ?_⟩
  apply WriteActions.file_kernel_result d space args.buffer args.count signal (fun _ _ h => h)
  · exact fun _ _ _ => same
  · intro context _ _ choice
    exact (weights_effect_signal_view context choice).trans same

private theorem retry {k : KernelData} {f : OpenFile} (args : Write.Arguments) {ctx last : Context} {out}
    (target : f.target = .file 7) (desc : WriteDescription ctx.kernel args.descriptor.toNat f)
    (same : writeSignalView ctx.kernel = writeSignalView k)
    (drops : ∀ c : Context, writeSignalView c.kernel = writeSignalView k →
      SendSignal.sendFileSizeSignal c = .ok ((),c))
    (ran : (growingStacks (Write.execute args)).run ctx = .ok (out,last)) :
    ∃ value, out = .returns value ∧ writeSignalView last.kernel = writeSignalView k := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at desc same ran
  generalize answersEq : ctx.answers = answers at ran
  clear stateEq answersEq fuelEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · exact ih _ (desc.grow _ _ _ _ _) (by unfold StackGrowth.grow; split <;> exact same) _ ran
      · contradiction
    · rename_i value mid handler
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact body (last := mid) args target desc same drops handler
    · contradiction

end ProvableZdr.Gate.Proof.Files
