import ProvableZdr.Gate.Proof.Files.UserCopy
import LinuxUserProofs.Instructions.Syscall
import LinuxUserProofs.VM.StackGrowth

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Require a relation between the kernels of every successful generated step,
before LinuxUser handles a trap, repairs a page, or records a syscall. -/
def GeneratedStepRelation (R : KernelData → KernelData → Prop) : Prop :=
  ∀ (s u : KernelState) (tsc : BitVec 64) (fault : Bool),
  letI : X86.Machine.Bindings := {P.bindings with timestamp := fun {_} => ⟨pure tsc⟩}
  X86.Machine.step s (Attempt.translation fault) Attempt.delivery {} = some (.next u) →
    R s.external u.external

/-- Expected consequence of the generated step's unary platform-hook frame.
The generated successor is taken before the kernel repairs a page fault or
handles a system call. -/
def GeneratedStepFrame : Prop := GeneratedStepRelation CopyFrame

private theorem repaired {k u : KernelData} {tid trap}
    (ran : Attempt.repairWrite? k tid trap = some u) : CopyFrame k u := by
  unfold Attempt.repairWrite? at ran
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ran
  obtain ⟨_,_,t,_,m,_,_,_,after,copy,rfl⟩ := ran
  have kept := (show CopyFrame k ((k.copyFilePage t.space (trap.cr2.toNat / BackingStore.pageSize)).getD k) from
    cow_page k t.space (trap.cr2.toNat / BackingStore.pageSize))
  rw [copy,Option.getD_some] at kept
  exact kept.trans (.modifyTask _ _ _)

private theorem stack_frame {k u : KernelData} {tid trap fails}
    (ran : Attempt.growStack? k tid trap fails = some u) : CopyFrame k u := by
  unfold Attempt.growStack? at ran
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at ran
  obtain ⟨_,_,t,_,tail⟩ := ran
  split at tail <;> try contradiction
  rename_i start count perm kind grow
  cases Option.some.inj tail
  apply CopyFrame.trans _ (.modifyTask _ _ _)
  have lookup : ∃ addr, ∃ m : AddressSpace.Mapping, k.mappingAt? t.space addr = some m ∧ m.kind = kind := by
    unfold StackGrowth.outcome at grow
    (try dsimp only at grow); split at grow <;> try contradiction
    rename_i sp space
    (try dsimp only at grow); split at grow <;> try contradiction
    (try dsimp only at grow); split at grow <;> try contradiction
    rename_i page stack above
    (try dsimp only at grow); split at grow <;> try contradiction
    (try dsimp only at grow); split at grow <;> try contradiction
    cases grow
    have atPage := ((VM.entryGT_iff _ _ _ _).mp above).1
    refine ⟨page * BackingStore.pageSize,stack,?_,rfl⟩
    simpa [KernelData.mappingAt?,AddressSpace.mappingAt?,space,BackingStore.pageSize,
      LinuxUserProofs.Memory.getElem?_mappings] using atPage
  obtain ⟨addr,m,found,rfl⟩ := lookup
  constructor
  · unfold StackGrowth.grow; split <;> rfl
  · unfold StackGrowth.grow; split <;> rfl
  · exact fun old => grow_references old (mapping_file_bound old found)

private def attemptedState : Attempt.Result → Option KernelState
  | .completed s | .syscall s | .trap _ s => some s
  | .gap _ | .reject => none

private theorem classified {s u : KernelState} {tid}
    (found : attemptedState (Attempt.classify tid s) = some u) : s = u := by
  unfold Attempt.classify at found
  repeat' first | exact Option.some.inj found | contradiction | split at found

private theorem restarting_relation (R : KernelData → KernelData → Prop)
    (trans : ∀ {a b c}, R a b → R b c → R a c) (generated : GeneratedStepRelation R)
    (cow : ∀ {k u tid trap}, Attempt.repairWrite? k tid trap = some u → R k u)
    (stack : ∀ {k u tid trap fails}, Attempt.growStack? k tid trap fails = some u → R k u) (tid : Tid) (tsc : BitVec 64)
    (fault : Bool) (fuel : Nat) (s u : KernelState) (fail : Option Nat) (bits : List Bool)
    (found : attemptedState (Attempt.runRestarting P tid tsc fault fail (fun _ _ => {}) fuel bits s) = some u) :
    R s.external u.external := by
  induction fuel generalizing s fail bits with
  | zero => contradiction
  | succ fuel ih =>
    rw [Attempt.runRestarting] at found
    split at found <;> try contradiction
    split at found <;> try contradiction
    rename_i after executed
    have first : R s.external after.external :=
      generated (attemptState s bits) after tsc fault executed
    cases k : Attempt.classify tid after with
    | reject => simp [k,attemptedState] at found
    | gap g => simp [k,attemptedState] at found
    | completed v =>
      have eq := classified (tid := tid) (s := after) (u := v) (by simp [k,attemptedState])
      simp only [k,attemptedState,Option.some.injEq] at found
      exact found ▸ eq ▸ first
    | syscall v =>
      have eq := classified (tid := tid) (s := after) (u := v) (by simp [k,attemptedState])
      simp only [k,attemptedState,Option.some.injEq] at found
      exact found ▸ eq ▸ first
    | trap trap stopped =>
      have eq := classified (tid := tid) (s := after) (u := stopped) (by simp [k,attemptedState])
      subst stopped
      rw [k] at found
      dsimp only at found
      split at found
      · rename_i fixed repaired
        exact trans first (trans (cow repaired) (ih _ _ _ found))
      · split at found
        · rename_i fixed grown
          exact trans first (trans (stack grown) (ih _ _ _ found))
        · exact Option.some.inj found ▸ first

/-- Compose any transitive kernel relation over the generated step and each
successful repair during a single instruction attempt. -/
theorem attempt_relation (R : KernelData → KernelData → Prop)
    (trans : ∀ {a b c}, R a b → R b c → R a c) (generated : GeneratedStepRelation R)
    (cow : ∀ {k u tid trap}, Attempt.repairWrite? k tid trap = some u → R k u)
    (stack : ∀ {k u tid trap fails}, Attempt.growStack? k tid trap fails = some u → R k u)
    {s u : KernelState} {tid} (i : StepInputs)
    (task : KernelData.UserExecution s.external tid)
    (found : (Attempt.run P s task i = .completed u) ∨ (Attempt.run P s task i = .syscall u) ∨
      (∃ trap, Attempt.run P s task i = .trap trap u)) : R s.external u.external := by
  have done_ : attemptedState (Attempt.run P s task i) = some u := by
    rcases found with h | h | ⟨trap,h⟩ <;> simp [h,attemptedState]
  unfold Attempt.run at done_
  split at done_ <;> try contradiction
  exact restarting_relation R trans generated cow stack _ _ _ _ _ _ _ _ done_

/-- The full instruction attempt for any task: retrying a copy-on-write fault
or growing a stack leaves the socket table and all allocator reference bounds
intact. The same result covers the syscall and unrepaired trap successors. -/
theorem attempt_frame (generated : GeneratedStepFrame) {s u : KernelState} {tid} (i : StepInputs)
    (task : KernelData.UserExecution s.external tid)
    (found : (Attempt.run P s task i = .completed u) ∨ (Attempt.run P s task i = .syscall u) ∨
      (∃ trap, Attempt.run P s task i = .trap trap u)) : CopyFrame s.external u.external :=
  attempt_relation CopyFrame CopyFrame.trans generated repaired stack_frame i task found

/-- Carry a kernel relation through normal and syscall successors, or identify
the unrepaired trap and the precise kernel presented to signal delivery. -/
theorem run_relation_or_trapped (R : KernelData → KernelData → Prop)
    (attempted : ∀ {s u : KernelState} {tid} (i : StepInputs) (t : KernelData.UserExecution s.external tid),
      Attempt.run P s t i = .completed u ∨ Attempt.run P s t i = .syscall u ∨
        (∃ fault, Attempt.run P s t i = .trap fault u) → R s.external u.external)
    (entered : ∀ {k u t} (caller : KernelData.UserExecution u t) (entry : SyscallEntry),
      R k u → R k (u.setTask t {caller.task with phase := .syscall entry})) {s u : KernelState} {i es}
    (step : Engine.step P s (.run i) = .next u es) :
    R s.external u.external ∨
      ∃ (tid : Tid) (task : KernelData.UserExecution s.external tid)
        (after : KernelState) (trap : Trap) (ref : KernelData.TaskAt after.external tid),
        s.external.current = some tid ∧ s.external.userExecution? tid = some task ∧
        Attempt.run P s task i = .trap trap after ∧ after.external.taskAt? tid = some ref ∧
        R s.external after.external ∧
        Engine.trapped P after ref trap i.failingFrameGrowths = .next u es := by
  cases curr : s.external.current with
  | none => simp [Engine.step,curr] at step
  | some tid =>
    simp only [Engine.step,curr,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false] at step
    cases user : s.external.userExecution? tid with
    | none => rw [user] at step; contradiction
    | some task =>
      simp only [user] at step
      cases attempt : Attempt.run P s task i with
      | completed next =>
        rw [attempt] at step; cases step
        exact .inl (attempted i task (.inl attempt))
      | syscall next =>
        simp only [attempt] at step
        cases callerFound : next.external.userExecution? tid with
        | none => rw [callerFound] at step; contradiction
        | some caller =>
          rw [callerFound] at step; cases step
          exact .inl (entered caller _ (attempted i task (.inr (.inl attempt))))
      | trap fault next =>
        simp only [attempt] at step
        cases reached : next.external.taskAt? tid with
        | none => rw [reached] at step; contradiction
        | some ref =>
          rw [reached] at step
          exact .inr ⟨tid,task,next,fault,ref,rfl,user,attempt,reached,
            attempted i task (.inr (.inr ⟨_,attempt⟩)),step⟩
      | reject | gap => rw [attempt] at step; contradiction

/-- At an accepted run decision the tables are framed up to the point where
the kernel delivers an unrepaired trap. A syscall entry only saves the context
in the task table. The exceptional case names the actual trap handler step. -/
theorem run_frame_or_trapped (generated : GeneratedStepFrame) {s u : KernelState} {i es}
    (step : Engine.step P s (.run i) = .next u es) :
    CopyFrame s.external u.external ∨
      ∃ (tid : Tid) (task : KernelData.UserExecution s.external tid)
        (after : KernelState) (trap : Trap) (ref : KernelData.TaskAt after.external tid),
        s.external.current = some tid ∧ s.external.userExecution? tid = some task ∧
        Attempt.run P s task i = .trap trap after ∧ after.external.taskAt? tid = some ref ∧
        CopyFrame s.external after.external ∧
        Engine.trapped P after ref trap i.failingFrameGrowths = .next u es :=
  run_relation_or_trapped CopyFrame (fun i t => attempt_frame generated i t)
    (fun _ _ prior => prior.trans (.setTask _ _ _)) step

end ProvableZdr.Gate.Proof.Files
