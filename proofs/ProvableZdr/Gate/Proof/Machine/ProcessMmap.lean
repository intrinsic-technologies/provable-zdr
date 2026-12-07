import ProvableZdr.Gate.Proof.Machine.ProcessStorage

namespace ProvableZdr.Gate.Proof.Procs.MmapCall
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Walk
open LinuxUser.Syscalls.Memory.Mmap
open Files.WriteActions.KernelKeeps

/-- Placement failure either preserves the space or splits/unmaps the range being replaced. -/
private theorem resolve {α : Type} {sp minimum args form} (k : KernelData) (sid : AddressSpaceId)
    (choice : Choice sp minimum args form) (check : Nat → Option Errno)
    (failed : Syscalls.Effect → α) (success : Nat → α) (pred : α → Prop)
    (onFailure : ∀ e, MemoryFrame k e.kernel → pred (failed e))
    (onSuccess : ∀ a, pred (success a)) : pred (choice.resolve k sid check failed success) := by
  cases choice <;> simp only [Choice.resolve] <;>
    repeat' first
      | (apply onFailure; dsimp only [Syscalls.Effect.returning]; repeat' first | exact .refl _ | exact MemoryFrame.modifySpace .. | split)
      | apply onSuccess
      | split

private theorem anonymous (k sid space args) (choice : Choice space k.placementFloor args (Form.ofAnonymous args)) :
    MemoryFrame k (Memory.Mmap.effect k sid space args choice).kernel := by
  unfold Memory.Mmap.effect
  split
  · exact .refl _
  · apply resolve k sid choice _ id _ (fun e => MemoryFrame k e.kernel) (fun _ kept => kept)
    intro addr
    exact MemoryFrame.fresh ..

private theorem failedFile (k sid sp args src) (choice : Choice sp k.placementFloor args (Form.ofFile args src.waits (src.preUnmapRefused sp k.capMmapFloor args)))
    {failure} (bad : selectFile k sid sp args src choice = .error failure) : MemoryFrame k failure.kernel := by
  cases src <;> cases choice <;> simp only [selectFile, Choice.resolve] at bad
  all_goals repeat' first
    | contradiction
    | (cases bad; dsimp only [Syscalls.Effect.returning]; repeat' first | exact .refl _ | exact MemoryFrame.modifySpace .. | split)
    | split at bad

section
variable {S : KernelData → Prop}
variable (memory : ∀ {k u}, S k → MemoryFrame k u → S u)
variable (sync : ∀ {k}, S k → ∀ file, S (KernelData.syncFile k file))

include memory sync in
private theorem installedFile {k} (h : S k) (sid args file addr writable populated) :
    S (installFile k sid args file addr writable populated).kernel := by
  unfold installFile mapFilePages
  exact memory (sync (memory h (MemoryFrame.modifySpace ..)) file) (MemoryFrame.pages ..)

private theorem choiceRead (sp minimum args form) : Reads (Choice.read sp minimum args form) := by
  unfold Choice.read
  repeat' reads_step

private theorem sourceRead (k tab args) : Reads (Source.resolve k tab args) := by
  unfold Source.resolve
  repeat' first | with_reducible apply Reads.descriptor | (rintro _ _ _ ⟨⟩ <;> rfl) | reads_step

private theorem countRead (args limit) : Reads (PopulatedCount.read args limit) := by
  intro ctx last v ran
  unfold PopulatedCount.read at ran
  cases pop : populatesCopies args <;>
    simp only [pop, Bool.not_true, Bool.not_false, Bool.false_eq_true] at ran
  · cases ran; rfl
  · obtain ⟨a, mid, got, tail⟩ := run_bind_ok ran
    have same := Reads.answer got
    cases a <;> try (cases tail; done)
    rename_i pages
    simp only [PopulatedCount] at tail
    by_cases ok : pages ≤ limit
    · with_unfolding_all rw [dite_eq_left ok] at tail
      cases tail; exact same
    · with_unfolding_all rw [dite_eq_right ok] at tail; cases tail

private theorem methodRead {k tab} (d : LinuxUser.Syscalls.Files.DescriptorContext k tab) {method}
    (routed : LinuxUser.Syscalls.Files.FileOperations.mmapRoute d = .method method) (req) : Reads (method req) := by
  unfold LinuxUser.Syscalls.Files.FileOperations.mmapRoute at routed
  generalize eq : d.openFile.target = target at routed
  cases target <;> try contradiction
  case driver file =>
    injection routed with same
    subst method
    cases file with
    | null _ | nsm _ => apply Reads.ret
    | kvm object =>
      cases object <;> try apply Reads.ret
      simp only [DriverFile.mapping]
      apply Execs.reads_map
      unfold Kvm.vcpuMapping
      repeat' reads_step

local macro "mmap_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible refine action_inspect _ (fun _ held => ?_)
  | with_reducible exact action_read (choiceRead ..)
  | with_reducible exact action_read Reads.task
  | with_reducible exact action_read Reads.space
  | with_reducible exact action_read Reads.table
  | with_reducible apply Files.WriteActions.KernelKeeps.ret
  | with_reducible apply Files.WriteActions.KernelKeeps.stop
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | split)

set_option maxHeartbeats 1000000 in
include memory sync in
private theorem file (args) : Files.WriteActions.KernelKeeps S (executeFile args) := by
  unfold executeFile
  -- lean-x86 opens `executeFile` with a `fileSupported` check.
  cases sup : fileSupported args <;>
    simp only [sup, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
  all_goals repeat' first
    | (apply Files.WriteActions.KernelKeeps.effect; assumption)
    | (apply Files.WriteActions.KernelKeeps.effect; exact installedFile memory sync (by assumption) ..)
    | (apply Files.WriteActions.KernelKeeps.effect; exact memory (by assumption) (failedFile _ _ _ _ _ _ (by assumption)))
    | with_reducible exact action_read (sourceRead ..)
    | with_reducible exact action_read (countRead ..)
    | mmap_step

include memory in
private theorem unmapped {k tab} (held : S k) (args)
    (d : LinuxUser.Syscalls.Files.DescriptorContext k tab) : Files.WriteActions.KernelKeeps S (executeDriverWithoutMmap args d) := by
  unfold executeDriverWithoutMmap
  repeat' first
    | (apply Files.WriteActions.KernelKeeps.effect; exact held)
    | (apply Files.WriteActions.KernelKeeps.effect; apply resolve k _ _ _ id _ (fun e => S e.kernel)
        (fun _ kept => memory held kept) (fun _ => held))
    | mmap_step

include memory in
private theorem driver (args opened noExec mapping) :
    Files.WriteActions.KernelKeeps S (executeDriverMapping args opened noExec mapping) := by
  have failed (k sid sp) {minimum} (ch : Choice sp minimum args .driver) (test : Nat → Option Errno) {e}
      (bad : ch.resolve k sid test Except.error Except.ok = .error e) : MemoryFrame k e.kernel := by
    exact resolve k sid ch test (Except.error (α := Nat)) Except.ok (fun res => res = .error e → MemoryFrame k e.kernel)
      (fun e' f equal => by cases equal; exact f) (fun _ equal => nomatch equal) bad
  unfold executeDriverMapping
  repeat' first
    | (apply Files.WriteActions.KernelKeeps.effect; assumption)
    | (apply Files.WriteActions.KernelKeeps.effect; exact memory (by assumption) (failed _ _ _ _ _ (by assumption)))
    | (apply Files.WriteActions.KernelKeeps.effect; exact memory (by assumption) (MemoryFrame.modifySpace ..))
    | mmap_step

set_option maxHeartbeats 2200000 in
include memory sync in
theorem body_preserves (args) : Files.WriteActions.KernelKeeps S (Memory.Mmap.execute args) := by
  unfold Memory.Mmap.execute
  repeat' first
    | (apply Files.WriteActions.KernelKeeps.effect; exact memory (by assumption) (anonymous ..))
    | with_reducible apply unmapped memory (by assumption)
    | with_reducible exact driver memory ..
    | with_reducible exact file memory sync _
    | with_reducible exact action_read (methodRead _ (by assumption) _)
    | with_reducible exact action_read (Reads.descriptor ..)
    | mmap_step

end

/-- Anonymous, file and driver mappings change the contents of existing address spaces.
File mappings can also populate pages and synchronize backing across other spaces. -/
theorem completed {s u : KernelState} {child tid answers raw r es} (mi : MachineInv s) (old : Facts s.external child)
    (ran : Syscalls.execute s.external 9 raw answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child := by
  apply HandlerResult.complete _ done_
  exact Handles.dispatch (handler := Syscalls.Handler.returning fun a => Memory.Mmap.execute (.decode a))
    (.of_machine mi old) rfl (Handles.returning (body_preserves (fun h m => HandlerState.memory h m) (fun h f => HandlerState.syncFile h f) _)) ran

end ProvableZdr.Gate.Proof.Procs.MmapCall
