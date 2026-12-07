import ProvableZdr.Gate.Proof.Machine.ProcessHandlers

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls
open Files.WriteActions.KernelKeeps

private theorem protect_frame (k sid space args choice) :
    MemoryFrame k (Memory.Mprotect.effect k sid space args choice).kernel := by
  unfold Memory.Mprotect.effect Memory.Mprotect.protect
  repeat' first
    | exact .refl _
    | exact MemoryFrame.modifySpace ..
    | exact (MemoryFrame.modifySpace ..).trans (MemoryFrame.modifySpace ..)
    | split

private theorem unmap_frame {space} (k sid args) (choice : Memory.Munmap.Choice space args) :
    MemoryFrame k (Memory.Munmap.effect k sid args choice).kernel := by
  cases choice <;> cases valid : Memory.Munmap.valid args <;>
    simp only [Memory.Munmap.effect, valid, Bool.false_eq_true, ite_false, ite_true, Effect.returning] <;>
    first | exact .refl _ | exact MemoryFrame.modifySpace ..

private theorem range_choice (n errors) : Walk.Reads (Memory.RangeChoice.read n errors) := by
  unfold Memory.RangeChoice.read
  repeat' reads_step

private theorem unmap_choice (space args) : Walk.Reads (Memory.Munmap.Choice.read space args) := by
  unfold Memory.Munmap.Choice.read
  repeat' reads_step

local macro "mapping_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact action_read Walk.Reads.space
  | with_reducible exact task
  | with_reducible exact process
  | with_reducible exact answer
  | with_reducible apply ret
  | with_reducible apply stop
  | with_reducible apply branch
  | with_reducible refine seq ?_ (fun _ => ?_)
  | split)

theorem protect_body_preserves {S : KernelData → Prop}
    (memory : ∀ {k u}, S k → MemoryFrame k u → S u) (args : Memory.Mprotect.Arguments) :
    Files.WriteActions.KernelKeeps S (Memory.Mprotect.execute args) := by
  unfold Memory.Mprotect.execute
  repeat' first
    | (apply effect; exact memory (by assumption) (protect_frame ..))
    | with_reducible exact action_read (range_choice ..)
    | with_reducible refine action_inspect _ (fun _ h => ?_)
    | mapping_step

theorem unmap_body_preserves {S : KernelData → Prop}
    (memory : ∀ {k u}, S k → MemoryFrame k u → S u) (args : Memory.Munmap.Arguments) :
    Files.WriteActions.KernelKeeps S (Memory.Munmap.execute args) := by
  unfold Memory.Munmap.execute
  repeat' first
    | (apply effect; exact memory (by assumption) (unmap_frame ..))
    | with_reducible exact action_read (unmap_choice ..)
    | with_reducible refine action_inspect _ (fun _ h => ?_)
    | mapping_step

/-- lean-x86: the data-limit refusal is a pure `dataRefusal`; the reply's answer is
`Brk.Choice.read`. -/
private theorem brk_choice (unresolved crosses) : Walk.Reads (Memory.Brk.Choice.read unresolved crosses) := by
  unfold Memory.Brk.Choice.read
  repeat' reads_step

set_option maxHeartbeats 2000000 in
/-- The brk handler edits only its actual caller's VM. On a growth the only
backing operation is native zeroed allocation. -/
theorem break_body_at {S : KernelData → Prop} {c last : Context} {args v} (old : S c.kernel)
    (edit : ∀ t, c.kernel.currentTask? = some t → ∀ k f, S k → S (k.modifySpace t.space f))
    (fresh : ∀ t, c.kernel.currentTask? = some t → ∀ k a n perm, S k → S (k.mapFreshPages t.space a n perm))
    (ran : (Memory.Brk.execute args).run c = .ok (v,last)) : S last.kernel := by
  unfold Memory.Brk.execute at ran
  obtain ⟨t, mid, first, rest⟩ := run_bind_ok ran
  obtain ⟨rfl, found⟩ := run_getCurrentTask first
  have update (f : KernelData → KernelData) (keep : ∀ k, S k → S (f k)) :
      Files.WriteActions.KernelKeeps S (modifyKernel f) := by
    rintro _ _ _ h ⟨⟩; exact keep _ h
  suffices keep : Files.WriteActions.KernelKeeps S _ from keep old rest
  repeat' first
    | (apply update; intro k h; first | exact edit t found k _ h | exact fresh t found k _ _ _ h)
    | with_reducible exact action_read (brk_choice ..)
    | with_reducible exact getState
    | mapping_step

theorem break_body_preserves {S : KernelData → Prop}
    (memory : ∀ {k u}, S k → MemoryFrame k u → S u) (args : Memory.Brk.Arguments) :
    Files.WriteActions.KernelKeeps S (Memory.Brk.execute args) := by
  intro c last v old ran
  exact break_body_at old (fun t _ k f h => memory h (MemoryFrame.modifySpace k t.space f))
    (fun t _ k a n p h => memory h (MemoryFrame.fresh k t.space a n p _ _)) ran

/-- Protecting pages, unmapping pages, or moving the program break changes an existing address space. -/
theorem mappings_completed {s u : KernelState} {tid nr raw answers r es child}
    (mi : MachineInv s) (old : Facts s.external child) (number : nr = 10 ∨ nr = 11 ∨ nr = 12)
    (ran : Syscalls.execute s.external nr raw answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child := by
  apply HandlerResult.complete _ done_
  rcases number with rfl | rfl | rfl
  · exact Handles.dispatch (handler := Handler.returning fun raw => Memory.Mprotect.execute
      (Memory.Mprotect.Arguments.decode raw)) (.of_machine mi old) rfl (Handles.returning (protect_body_preserves HandlerState.memory _)) ran
  · exact Handles.dispatch (handler := Handler.returning fun raw => Memory.Munmap.execute
      (Memory.Munmap.Arguments.decode raw)) (.of_machine mi old) rfl (Handles.returning (unmap_body_preserves HandlerState.memory _)) ran
  · exact Handles.dispatch (handler := Handler.returning fun raw => Memory.Brk.execute
      (Memory.Brk.Arguments.decode raw)) (.of_machine mi old) rfl (Handles.returning (break_body_preserves HandlerState.memory _)) ran

end ProvableZdr.Gate.Proof.Procs
