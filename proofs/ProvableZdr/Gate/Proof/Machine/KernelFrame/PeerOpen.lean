import ProvableZdr.Gate.Proof.Machine.KernelFrame.PeerGrowth
import ProvableZdr.Gate.Proof.Machine.KernelFrame.PeerRetry
import ProvableZdr.Gate.Proof.Machine.ProcessOpen
import ProvableZdr.Gate.Contracts.Launch.ModelMetadata

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

private theorem open_effect_byte {k rs req} (choice : Open.Choice k rs req)
    (noTrunc : ∀ device, req.truncates device = false) (a : Nat) :
    gateByteData (Open.effect k rs req choice).kernel a = gateByteData k a := by
  cases choice with
  | openedExisting _ _ _ file md _ _ target next got =>
    obtain rfl := Files.open_target_kernel got
    simp only [Open.effect, Files.truncate_on_open_eq, noTrunc, Bool.false_and, Bool.false_eq_true, ite_false]
    rfl
  | created => rfl
  | failed _ why =>
    cases why <;> try rfl
    case truncation requested _ _ _ =>
      simp only [noTrunc, Bool.false_eq_true] at requested

/-- A child's measured open has O_TRUNC clear. Every readable isolated parent byte
survives path-copy stack growth, open effects and the driver sweep. -/
theorem peer_open_readable {h s w tid answers r a b} (inv : Invariant installed h s w) (mi : MachineInv s)
    (pk : PrefixData s.external) (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (nr : Engine.syscallNumber call.entry.context = 2)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (read : Control.gateByte s a = some b) (readonly : ReadOnlyIsolatedAt s.external a) :
    Control.gateByte {s with external := r.kernel} a = some b := by
  let raw := Engine.syscallArguments call.entry.context
  have flags : raw.arg2 = Llama2c.openFlagsRO :=
    ((mi.childCalls.noWriteOpen tid child call).2.2.2.2.2 nr).2.1
  have noTrunc (device : Bool) : (Open.Arguments.decode raw).toRequest.truncates device = false := by
    simp only [Open.Arguments.decode, Open.Arguments.toRequest, Open.Request.truncates]
    rw [flags]
    simp only [Open.Request.build]
    cases device <;> decide +kernel
  rw [nr] at ran
  have which : catalog.lookup 2 = some (Handler.returning fun a => growingStacks (Open.execute (.decode a))) := rfl
  obtain ⟨_, last, space, post, body, _, sweep, result⟩ := Files.dispatch_return which ran
  change Kvm.releaseUnheld space last = .ok ((), post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ (Procs.OpenCall.body_referenced mi body)] at sweep
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  change gateByteData r.kernel a = some b
  rw [result]
  apply stack_retries_with
    (S := fun k => PrefixData k ∧ ParentReads s.external k ∧ k.tasks = s.external.tasks)
    (Q := fun _ k => gateByteData k a = some b) ⟨pk, .refl _, rfl⟩ _ _ body
  · rintro c id start count rem stack ⟨pre, reads, tasks⟩ failed boundary
    have valid := PrefixSyscalls.openBody_grew (P := fun _ => True) pre failed
    refine ⟨prefix_at_growth pre valid boundary, reads.trans (.grow valid boundary), ?_⟩
    unfold StackGrowth.grow
    split <;> exact tasks
  · rintro c next val ⟨_, reads, tasks⟩ finished
    obtain ⟨rs, choice, _, actual, _⟩ := Files.open_run_effect (request := (Open.Arguments.decode raw).toRequest) finished
    rw [actual, open_effect_byte choice noTrunc]
    exact reads.readable (u := {s with external := c.kernel}) inv mi pk.bssValid
      (by simp only [KernelData.task?, tasks]) read readonly

end ProvableZdr.Gate.Proof.KernelFrame
