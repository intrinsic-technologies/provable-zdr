import ProvableZdr.Gate.Proof.Machine.KernelFrame.Storage
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Growth
import ProvableZdr.Gate.Proof.Machine.RunTrap
import ProvableZdr.Gate.Proof.Machine.ChildKept
import ProvableZdr.Gate.Proof.Files.DefaultRun

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- Kernel mutations of instruction attempts, in execution order including retries. -/
inductive RunEdits : KernelData → KernelData → Prop where
  | generated {k u} : Files.GeneratedExternal k u → RunEdits k u
  | repair {k u tid trap} : Attempt.repairWrite? k tid trap = some u → RunEdits k u
  | growth {k u tid trap fails} : Attempt.growStack? k tid trap fails = some u → RunEdits k u
  | syscall {k tid} (caller : KernelData.UserExecution k tid) (entry : SyscallEntry) :
      RunEdits k (k.setTask tid {caller.task with phase := .syscall entry})
  | groupExit {k : KernelData} {pid proc} (signal : Nat)
      (found : k.process? pid = some proc) (child : pid ≠ .namespaceInit) :
      RunEdits k (VM.startGroupExitMembers k pid proc (.killed signal true) (k.threadsInOrder pid))
  | trans {k m u} : RunEdits k m → RunEdits m u → RunEdits k u

theorem run_edits {s u i es} (mi : MachineInv s)
    (step : Engine.step P s (.run i) = .next u es) : RunEdits s.external u.external := by
  have attempt := @Files.attempt_relation RunEdits RunEdits.trans
    (fun s u stamp fault ran => .generated (ProvableZdr.Gate.FrameProofs.generatedPlatformFrame s u stamp fault ran))
    (fun h => .repair h) (fun h => .growth h)
  rcases Files.run_relation_or_trapped RunEdits (fun i caller result => attempt i caller result)
      (fun caller entry h => h.trans (.syscall caller entry)) step with
    kept | ⟨tid, task, mid, trap, ref, _, _, ran, _, kept, edge⟩
  · exact kept
  · obtain ⟨proc, sig, found, child, rfl⟩ := accepted_trap_groupExit mi task ran ref edge
    exact kept.trans (.groupExit sig found child)

theorem RunEdits.limits {k u} (edits : RunEdits k u) :
    Files.writerLimits u = Files.writerLimits k ∧ k.backing.nextPage ≤ u.backing.nextPage := by
  induction edits with
  | generated frame =>
      refine ⟨?_, frame.cursor⟩
      obtain ⟨_, eq | ⟨_, _, _, _, _, _, eq⟩⟩ := frame.changes <;> rw [eq] <;> rfl
  | repair repaired =>
      refine ⟨?_, by rw [Files.repairWrite_cursor repaired]; exact Nat.le_succ _⟩
      unfold Attempt.repairWrite? at repaired
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at repaired
      obtain ⟨_, _, _, _, _, _, _, _, mid, copy, rfl⟩ := repaired
      unfold KernelData.copyFilePage at copy
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copy
      obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := copy
      rfl
  | @growth k v tid trap fails grow =>
      obtain ⟨_, _, task, start, count, perm, kind, _, _, rfl⟩ := growStack?_eq_some grow
      constructor
      · unfold StackGrowth.grow
        split <;> rfl
      · change k.backing.nextPage ≤ (StackGrowth.grow k task.space start count perm kind).backing.nextPage
        rw [VM.stackGrowth_nextPage]
        exact Nat.le_add_right _ _

  | syscall => exact ⟨rfl, Nat.le_refl _⟩
  | @groupExit k pid proc signal found child =>
    have kept := Stored.groupExit k pid proc (.killed signal true) (k.threadsInOrder pid)
    exact ⟨kept.writer, Nat.le_of_eq (congrArg BackingStore.nextPage kept.backing).symm⟩
  | trans _ _ a b => exact ⟨b.1.trans a.1, Nat.le_trans a.2 b.2⟩

/-- Resource projections shared by instruction-step consumers. -/
structure Run (k u : KernelData) : Prop where
  edits : RunEdits k u
  files : Files.CopyFrame k u
  pages : PageStep k u
  limits : Files.writerLimits u = Files.writerLimits k ∧ k.backing.nextPage ≤ u.backing.nextPage
  tasks : ChildKept k u ∨ ∃ tid mid caller entry, k.current = some tid ∧
    ChildKept k mid ∧ mid.task? tid = some caller ∧ u = mid.setTask tid {caller with phase := .syscall entry}

theorem run {s u i es} (mi : MachineInv s) (step : Engine.step P s (.run i) = .next u es) :
    Run s.external u.external :=
  let platform := ProvableZdr.Gate.FrameProofs.generatedPlatformFrame
  let edits := run_edits mi step
  ⟨edits, Files.run_default_frame platform mi.pid1.pid1Process mi.defaultActions step,
    PageStep.run platform parentGrowth mi.pid1.pid1Process mi.defaultActions step,
    edits.limits, ChildKept.run platform mi.pid1.pid1Process mi.defaultActions step⟩

end ProvableZdr.Gate.Proof.KernelFrame
