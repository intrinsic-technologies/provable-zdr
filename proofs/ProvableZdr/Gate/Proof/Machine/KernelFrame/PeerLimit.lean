import ProvableZdr.Gate.Proof.Machine.KernelFrame.DispatchReturn
import ProvableZdr.Gate.Proof.Machine.KernelFrame.LimitChange
import ProvableZdr.Gate.Proof.Machine.KernelFrame.PeerRetry
import ProvableZdr.Gate.Proof.Machine.KernelFrame.PeerGrowth

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

private structure LimitRead (k : KernelData) (tid : Tid) (v : KernelData) : Prop where
  reads : ParentReads k v
  current : v.current = some tid
  tasks : v.tasks = k.tasks
  free : VM.NoKvm v

private theorem LimitRead.copy {k tid v u addr bytes} (h : LimitRead k tid v) (child : tid ≠ pid1)
    (stored : v.copyToUser addr bytes = some u) : LimitRead k tid u := by
  have edits := StoreEdits.copy stored
  have reads := ParentReads.of_stores edits child (fun _ eq => Option.some.inj (eq.symm.trans h.current))
  cases Procs.MemoryFrame.of_stores edits
  exact ⟨h.reads.trans reads, h.current, h.tasks, ⟨h.free.files,h.free.vms⟩⟩

private theorem LimitRead.grow {k tid u id start count stack} (h : LimitRead k tid u)
    (valid : ValidGrowthTarget u id start count)
    (found : u.mappingAt? ⟨id⟩ ((start + count) * BackingStore.pageSize) = some stack) :
    LimitRead k tid (StackGrowth.grow u ⟨id⟩ start count stack.permissions stack.kind) := by
  refine ⟨h.reads.trans (.grow valid found), ?_, ?_, ?_⟩
  all_goals unfold StackGrowth.grow; split
  all_goals first | exact h.current | exact h.tasks | exact ⟨h.free.files,h.free.vms⟩

/-- A child's prlimit64 may copy back the previous resource limit. Both the partial
copy and stack retries preserve every readable, isolated parent byte. -/
theorem peer_prlimit_readable {h s w tid answers r a b} (inv : Invariant installed h s w) (mi : MachineInv s)
    (pk : PrefixData s.external) (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (nr : Engine.syscallNumber call.entry.context = 302)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (read : Control.gateByte s a = some b) (readonly : ReadOnlyIsolatedAt s.external a) :
    Control.gateByte {s with external := r.kernel} a = some b := by
  rw [nr] at ran
  let raw := Engine.syscallArguments call.entry.context
  suffices result : LimitRead s.external tid r.kernel from result.reads.readable inv mi pk.bssValid
    (by simp only [KernelData.task?, result.tasks]) read readonly
  apply Walk.dispatch_noKvm (fun v : LimitRead s.external tid _ => v.free)
    (handler := Handler.returning fun raw => growingStacks (Prlimit64.execute (.decode raw))) rfl _ ran
  intro last out body
  obtain ⟨v, inner, _⟩ := Walk.returning_run body
  have initial : LimitRead s.external tid s.external := ⟨.refl _, call.selected, rfl, mi.pid1.noKvm⟩
  have action := PrefixSyscalls.limitBody_cur (fun _ => True) (some tid) (fun eq => child (Option.some.inj eq))
    (Prlimit64.Arguments.decode raw)
  apply stack_retries_with (S := fun k => PrefixData k ∧ LimitRead s.external tid k)
    (Q := fun _ k => LimitRead s.external tid k) ⟨pk, initial⟩ _ _ inner
  · rintro c id start count rem stack ⟨pre, frame⟩ failed boundary
    have valid := action.grew pre frame.current failed
    exact ⟨prefix_at_growth pre valid boundary, frame.grow valid boundary⟩
  · rintro c next val ⟨_, frame⟩ finished
    exact prlimit_body (fun stored prior => prior.copy child stored)
      (fun _ _ _ _ prior => ⟨prior.reads.trans (.of_tables), prior.current, prior.tasks,
        ⟨prior.free.files,prior.free.vms⟩⟩) _ frame finished

end ProvableZdr.Gate.Proof.KernelFrame
