import ProvableZdr.Gate.Proof.Sub.KfFields.SinkWalk
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkRead
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.PipesCatalog
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Dispatch
import ProvableZdr.Gate.Proof.Files.Dispatch

/-! # The sink's bytes across a syscall dispatch

`KeepB sink k u`: the bytes queued on pipe `sink` in `u` are those of `k`, or `u` has no pipe
`sink`. A handler conclusion of this form survives a later step that keeps a part of the pipe table
(`then_sub`), and a sink that is still there at the end has its old bytes (`bytes_of_present`).

The driver sweep after a returning handler keeps the pipe table (`driver_pipes`, the pipe copy of
`Files.driver_view`), so a dispatch keeps any relation that a pipe-and-task-preserving step extends
(`dispatch`). Every catalog row whose footprint keeps the pipes, other than `pipesPending`, keeps
the sink (`kept_row`). -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.SinkDispatch
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers
open ProvableZdr.Gate.Proof.Sub.CatalogFrames
open SinkRelease (PipesSub)
open SinkWalk (SinkSub)
open SinkRead (bytesOf)

/-- The bytes of `sink` are kept, or `sink` is gone. -/
def KeepB (sink : PipeId) (k u : KernelData) : Prop :=
  bytesOf u sink = bytesOf k sink ∨ u.pipe? sink = none

namespace KeepB
variable {sink : PipeId}

theorem refl (k : KernelData) : KeepB sink k k := .inl rfl

theorem of_sinkSub {k u : KernelData} (h : SinkSub sink k u) : KeepB sink k u := by
  rcases h with h | h
  · exact .inl (SinkRead.bytesOf_of_pipe h)
  · exact .inr h

theorem of_eq {k u : KernelData} (same : PipesEq k u) : KeepB sink k u :=
  .inl (SinkRead.bytesOf_of_pipes same)

theorem of_sub {k u : KernelData} (sub : PipesSub k u) : KeepB sink k u :=
  of_sinkSub (SinkSub.of_sub sub)

theorem of_bytes {k u : KernelData} (same : bytesOf u sink = bytesOf k sink) : KeepB sink k u := .inl same

/-- A later step that keeps or drops the sink keeps the conclusion. -/
theorem then_sub {k m u : KernelData} (h : KeepB sink k m) (step : SinkSub sink m u) : KeepB sink k u := by
  rcases step with step | step
  · rcases h with h | h
    · exact .inl ((SinkRead.bytesOf_of_pipe step).trans h)
    · exact .inr (step.trans h)
  · exact .inr step

theorem then_eq {k m u : KernelData} (h : KeepB sink k m) (step : PipesEq m u) : KeepB sink k u :=
  h.then_sub (SinkSub.of_eq step)

theorem then_pipes {k m u : KernelData} (h : KeepB sink k m) (step : u.pipes = m.pipes) : KeepB sink k u :=
  h.then_eq step

/-- A sink that is still there has its old bytes. -/
theorem bytes_of_present {k u : KernelData} (h : KeepB sink k u) (alive : (u.pipe? sink).isSome = true) :
    bytesOf u sink = bytesOf k sink := by
  rcases h with h | h
  · exact h
  · rw [h] at alive; cases alive

end KeepB

/-- Descriptor `fd` of the current task names an open description on a pipe (the monitor's
`Edge.callFile` of a reply). -/
def PipeAt (k : KernelData) (fd : Nat) : Prop :=
  ∃ tid task table entry f id, k.current = some tid ∧ k.task? tid = some task ∧
    k.fileTable? task.fileTable = some table ∧ table.descriptors.get? fd = some entry ∧
    k.openFiles.openFiles.get? entry.openFileId = some f ∧ f.target = .pipe id

/-- The current task's row is unchanged. -/
def CurrentKept (k u : KernelData) : Prop :=
  ∀ tid, k.current = some tid → u.task? tid = k.task? tid

theorem CurrentKept.of_tasks {k u : KernelData} (same : u.tasks = k.tasks) : CurrentKept k u := by
  intro tid _; unfold KernelData.task?; rw [same]

/-! ## The driver sweep -/

private def pview (k : KernelData) := (k.pipes, k.tasks)

private theorem consume (k : KernelData) (id : OpenFileId) :
    pview (k.consumeEventfdCounter id).2 = pview k := by
  unfold KernelData.consumeEventfdCounter
  repeat first | rfl | split

private theorem irq (k : KernelData) (vm : KvmVmId) : pview (k.releaseKvmVmIrqfds vm) = pview k := by
  unfold KernelData.releaseKvmVmIrqfds
  split
  · rfl
  · apply List.foldlRecOn (motive := fun u => pview u = pview k) _ _ rfl
    intro u before reg _
    dsimp only
    split <;> exact (consume u reg.openFileId).trans before

private theorem release (k : KernelData) (space : AddressSpaceId) («slots» : KvmVmId → Bool) :
    pview (k.releaseKvm space «slots») = pview k := by
  have files : pview k.releaseKvmFiles = pview k := by
    unfold KernelData.releaseKvmFiles
    apply List.foldlRecOn (motive := fun u => pview u = pview k) _ _ rfl
    rintro u prior ⟨id,f⟩ _
    dsimp only
    repeat first | exact prior | exact (irq u _).trans prior | split
  unfold KernelData.releaseKvm
  apply List.foldlRecOn (motive := fun u => pview u = pview k) _ _ files
  rintro u prior ⟨id,vm⟩ _
  dsimp only
  split
  · exact prior
  · unfold KernelData.destroyKvmVm
    split <;> first | exact prior | split <;> exact prior

/-- The driver sweep keeps the pipe table and the tasks. -/
theorem driver_pipes {ctx last : Context} {space : AddressSpaceId}
    (ran : (Driver.releaseUnheld space).run ctx = .ok ((),last)) :
    PipesEq ctx.kernel last.kernel ∧ last.kernel.tasks = ctx.kernel.tasks := by
  unfold Driver.releaseUnheld Kvm.releaseUnheld at ran
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at ran
  simp only [bind,Except.bind] at ran
  split at ran
  · contradiction
  · rename_i pair parsed
    cases ran
    have eq := release ctx.kernel space (fun id => !pair.1.contains id)
    exact ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩

/-- A catalog dispatch for a relation on the result that a step keeping the pipe table and the
tasks extends. -/
theorem dispatch {R : KernelData → Prop} {k : KernelData} {nr : BitVec 64}
    {raw answers cpu result} {handler : Handler} {post : Syscalls.Outcome → Prop}
    (which : catalog.lookup nr = some handler)
    (body : ∀ {last out},
      (handler raw).run { kernel := k, answers := answers, cpu := cpu } = .ok (out, last) →
      R last.kernel ∧ post out)
    (close : ∀ {mid u : KernelData}, R mid → PipesEq mid u → u.tasks = mid.tasks → R u)
    (done : Syscalls.execute k nr raw answers cpu = .ok result) :
    R result.kernel ∧ post result.outcome := by
  unfold Syscalls.execute at done
  rw [which] at done
  obtain ⟨last, whole, kernel⟩ := Walk.runOutcome_ok done
  rw [kernel]
  unfold withDriverReleaseOnReturn at whole
  obtain ⟨out, mid, bodyRan, rest⟩ := run_bind_ok whole
  obtain ⟨held, good⟩ := body bodyRan
  dsimp only at rest
  split at rest
  · obtain ⟨caller, c1, got, rest1⟩ := run_bind_ok rest
    obtain ⟨same, _⟩ := run_getCurrentTask got
    subst same
    obtain ⟨_, c2, sweep, tail⟩ := run_bind_ok rest1
    obtain ⟨o, l⟩ := Prod.mk.inj (Except.ok.inj tail)
    subst l
    rw [← o]
    obtain ⟨pe, ts⟩ := driver_pipes sweep
    exact ⟨close held pe ts, good⟩
  · obtain ⟨o, l⟩ := Prod.mk.inj (Except.ok.inj rest)
    subst l
    rw [← o]
    exact ⟨held, good⟩

/-- A dispatch whose handler keeps the sink keeps the sink. -/
theorem dispatch_keep {sink : PipeId} {k : KernelData} {nr : BitVec 64}
    {raw answers cpu result} {handler : Handler}
    (which : catalog.lookup nr = some handler)
    (body : ∀ {last out},
      (handler raw).run { kernel := k, answers := answers, cpu := cpu } = .ok (out, last) →
      KeepB sink k last.kernel)
    (done : Syscalls.execute k nr raw answers cpu = .ok result) : KeepB sink k result.kernel :=
  (dispatch (post := fun _ => True) which (fun ran => ⟨body ran, trivial⟩)
    (fun held pe _ => held.then_eq pe) done).1

/-- Every catalog row whose footprint keeps the pipes, other than `pipesPending`, keeps the
sink. -/
theorem kept_row {sink : PipeId} {k : KernelData} {nr : BitVec 64} {raw answers cpu result}
    (keeps : (footprint nr.toNat).pipes = false) (rest : nr.toNat ∉ pipesPending)
    (done : Syscalls.execute k nr raw answers cpu = .ok result) : KeepB sink k result.kernel := by
  cases which : catalog.lookup nr with
  | none => unfold Syscalls.execute at done; rw [which] at done; cases done
  | some handler =>
    exact dispatch_keep which (fun ran => KeepB.of_eq (catalog_pipes nr handler which rest raw ran keeps)) done

end ProvableZdr.Gate.Proof.Sub.KfFields.SinkDispatch
