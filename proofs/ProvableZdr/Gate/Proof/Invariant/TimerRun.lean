import ProvableZdr.Gate.Proof.Invariant.NoArmedTimer
import ProvableZdr.Gate.Proof.Files.CreateRun
import LinuxUserProofs.Step.Growth

namespace ProvableZdr.Gate.Proof.Timerfd
open Spec Spec.Gate LinuxUser LinuxUserProofs

private theorem repaired_files {k u tid trap} (ran : Attempt.repairWrite? k tid trap = some u) :
    u.openFiles = k.openFiles := by
  unfold Attempt.repairWrite? at ran
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ran
  obtain ⟨_,_,_,_,_,_,_,_,mid,copy,rfl⟩ := ran
  change mid.openFiles = k.openFiles
  unfold KernelData.copyFilePage at copy
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
  obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copy
  rfl

private theorem grown_files {k u tid trap fails} (ran : Attempt.growStack? k tid trap fails = some u) :
    u.openFiles = k.openFiles := by
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := growStack?_eq_some ran
  change (StackGrowth.grow _ _ _ _ _ _).openFiles = _
  unfold StackGrowth.grow
  split <;> rfl

/-- Every generated user instruction preserves open descriptions through all
copy-on-write and stack-growth retries, up to the delivery of a remaining trap. -/
theorem attempt_files (platform : Files.GeneratedPlatformFrame) {s u : KernelState} {tid}
    (i : StepInputs) (task : KernelData.UserExecution s.external tid)
    (ran : Attempt.run P s task i = .completed u ∨ Attempt.run P s task i = .syscall u ∨
      ∃ trap, Attempt.run P s task i = .trap trap u) :
    u.external.openFiles = s.external.openFiles := by
  apply Files.attempt_relation (fun k v => v.openFiles = k.openFiles)
    (fun a b => b.trans a) _ repaired_files grown_files i task ran
  intro s u tsc fault step
  obtain ⟨back,change⟩ := (platform s u tsc fault step).changes
  rcases change with eq | ⟨_,_,_,_,_,_,eq⟩ <;> rw [eq] <;> rfl

/-- Before the first fork, an accepted user turn cannot deliver a fatal trap
to global init with a default disposition. Syscall entry changes its phase only. -/
theorem sole_init_run_files (platform : Files.GeneratedPlatformFrame) {s u : KernelState} {i es}
    (single : VM.OnlyTask s pid1) (process : Pid1ProcessFacts s.external)
    (actions : ∀ p, s.external.process? .namespaceInit = some p → ∀ sig,
      (p.action sig).handler = Signal.SIG_DFL ∨ (p.action sig).handler = Signal.SIG_IGN)
    (step : Engine.step P s (.run i) = .next u es) : u.external.openFiles = s.external.openFiles := by
  obtain same | ⟨tid,task,_,trap,ref,_,_,ran,_,_,delivered⟩ := Files.run_relation_or_trapped
    (fun k v => v.openFiles = k.openFiles) (fun i t => attempt_files platform i t)
    (fun _ _ prior => prior) step
  · exact same
  · exact (Files.single_trap_reject platform single process actions task ran ref delivered).elim

end ProvableZdr.Gate.Proof.Timerfd
