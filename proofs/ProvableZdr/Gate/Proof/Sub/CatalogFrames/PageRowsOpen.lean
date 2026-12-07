import ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRows
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentOpen
import ProvableZdr.Gate.Proof.Machine.KernelFrame.PeerLimit

/-! # Page rows: open (2) and prlimit64 (302)

No new walk. Row 2 follows `peer_open_readable`
(`Machine/KernelFrame/PeerOpen.lean:23-60`): the stack retries (`stack_retries_with`), then the open
effect, whose page frame is `ParentFileMemory.effect`
(`Sub/ChildExecPath/ParentOpen.lean:38-60`); the child's flags have `O_TRUNC` clear, so the effect
keeps the spaces. Row 302 follows `peer_prlimit_readable`
(`Machine/KernelFrame/PeerLimit.lean:9-60`) with `prlimit_body`'s two edits (a user copy, a limit
update). Why not a catalog frame: no catalog frame states the spaces, the backing store or the task
spaces (`PageRows.lean`). -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRows
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files
open KernelFrame Sub.ExecIsolation.IsolationProof Sub.ChildExecPath

private abbrev openFrame := @(privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentOpen
  ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentFileMemory.effect)

/-- An open without truncation keeps the spaces. Adapted from
`Machine/KernelFrame/PeerOpen.lean:9-21` (`open_effect_byte`). -/
theorem open_spaces {k rs req} (choice : Open.Choice k rs req)
    (noTrunc : ∀ device, req.truncates device = false) :
    (Open.effect k rs req choice).kernel.spaces = k.spaces := by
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

/-- **Row 2.** -/
theorem openRow : RowIso [2] := by
  intro h s w answers tid r call inv mi pk child pending member ran start
  have nr : Engine.syscallNumber call.entry.context = 2 :=
    BitVec.eq_of_toNat_eq (List.mem_singleton.mp member)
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
  rw [result]
  apply stack_retries_with (S := fun k => PrefixData k ∧ Isolated k) (Q := fun _ k => Isolated k)
    ⟨pk, start⟩ _ _ body
  · rintro c id first count rem stack ⟨pre, iso⟩ failed boundary
    have valid := PrefixSyscalls.openBody_grew (P := fun _ => True) pre failed
    exact ⟨prefix_at_growth pre valid boundary, (retryGrow_keeps boundary).apply iso⟩
  · rintro c next val ⟨_, iso⟩ finished
    obtain ⟨rs, choice, _, actual, _⟩ :=
      Files.open_run_effect (request := (Open.Arguments.decode raw).toRequest) finished
    rw [actual]
    exact (Keeps.same (fun alloc => (openFrame alloc choice).pages alloc)
      (by simp only [KernelData.space?, open_spaces choice noTrunc])).apply iso

/-- The prlimit64 state: the isolation, the caller selected, no live KVM object. -/
structure LimitIso (tid : Tid) (v : KernelData) : Prop where
  iso : Isolated v
  current : v.current = some tid
  free : VM.NoKvm v

/-- Adapted from `Machine/KernelFrame/PeerLimit.lean:15-20` (`LimitRead.copy`). -/
theorem LimitIso.copy {tid v u addr bytes} (h : LimitIso tid v)
    (stored : v.copyToUser addr bytes = some u) : LimitIso tid u := by
  have edits := StoreEdits.copy stored
  have iso := (storeEdits_keeps edits).apply h.iso
  cases Procs.MemoryFrame.of_stores edits
  exact ⟨iso, h.current, ⟨h.free.files, h.free.vms⟩⟩

/-- Adapted from `Machine/KernelFrame/PeerLimit.lean:22-28` (`LimitRead.grow`). -/
theorem LimitIso.grow {tid u id start count stack} (h : LimitIso tid u)
    (found : u.mappingAt? ⟨id⟩ ((start + count) * BackingStore.pageSize) = some stack) :
    LimitIso tid (StackGrowth.grow u ⟨id⟩ start count stack.permissions stack.kind) := by
  refine ⟨(retryGrow_keeps found).apply h.iso, ?_, ?_⟩
  all_goals unfold StackGrowth.grow; split
  all_goals first | exact h.current | exact ⟨h.free.files, h.free.vms⟩

/-- **Row 302.** Adapted from `Machine/KernelFrame/PeerLimit.lean:30-58`. -/
theorem prlimitRow : RowIso [302] := by
  intro h s w answers tid r call inv mi pk child pending member ran start
  have nr : Engine.syscallNumber call.entry.context = 302 :=
    BitVec.eq_of_toNat_eq (List.mem_singleton.mp member)
  rw [nr] at ran
  let raw := Engine.syscallArguments call.entry.context
  suffices result : LimitIso tid r.kernel from result.iso
  apply Walk.dispatch_noKvm (fun v : LimitIso tid _ => v.free)
    (handler := Handler.returning fun raw => growingStacks (Prlimit64.execute (.decode raw))) rfl _ ran
  intro last out body
  obtain ⟨v, inner, _⟩ := Walk.returning_run body
  have initial : LimitIso tid s.external := ⟨start, call.selected, mi.pid1.noKvm⟩
  have action := PrefixSyscalls.limitBody_cur (fun _ => True) (some tid)
    (fun eq => child (Option.some.inj eq)) (Prlimit64.Arguments.decode raw)
  apply stack_retries_with (S := fun k => PrefixData k ∧ LimitIso tid k)
    (Q := fun _ k => LimitIso tid k) ⟨pk, initial⟩ _ _ inner
  · rintro c id first count rem stack ⟨pre, frame⟩ failed boundary
    have valid := action.grew pre frame.current failed
    exact ⟨prefix_at_growth pre valid boundary, frame.grow boundary⟩
  · rintro c next val ⟨_, frame⟩ finished
    exact prlimit_body (fun stored prior => prior.copy stored)
      (fun _ pid _ _ prior => ⟨(Keeps.same (PageStep.modifyProcess _ pid _) rfl).apply prior.iso,
        prior.current, ⟨prior.free.files, prior.free.vms⟩⟩) _ frame finished

end ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRows
