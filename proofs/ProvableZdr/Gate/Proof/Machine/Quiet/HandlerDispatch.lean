import ProvableZdr.Gate.Proof.Machine.Quiet.HandlerFrame
import ProvableZdr.Gate.Proof.Machine.ChildExit

namespace ProvableZdr.Gate.Proof.Quiet
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

private theorem irq_ttys (k : KernelData) (vm : KvmVmId) :
    (k.releaseKvmVmIrqfds vm).ttys = k.ttys := by
  have counter (v : KernelData) (file : OpenFileId) : (v.consumeEventfdCounter file).2.ttys = v.ttys := by
    unfold KernelData.consumeEventfdCounter
    repeat first | rfl | split
  unfold KernelData.releaseKvmVmIrqfds
  split
  · rfl
  · apply List.foldlRecOn (motive := fun (u : KernelData) => u.ttys = k.ttys) _ _ rfl
    rintro u same reg _
    dsimp only
    split <;> exact (counter u reg.openFileId).trans same

private theorem release_ttys (k : KernelData) (space : AddressSpaceId) («slots» : KvmVmId → Bool) :
    (k.releaseKvm space «slots»).ttys = k.ttys := by
  have files : k.releaseKvmFiles.ttys = k.ttys := by
    unfold KernelData.releaseKvmFiles
    apply List.foldlRecOn (motive := fun (u : KernelData) => u.ttys = k.ttys) _ _ rfl
    rintro u same ⟨id, f⟩ _
    dsimp only
    repeat first | exact same | exact (irq_ttys u _).trans same | split
  unfold KernelData.releaseKvm
  apply List.foldlRecOn (motive := fun (u : KernelData) => u.ttys = k.ttys) _ _ files
  rintro u same ⟨id, vm⟩ _
  dsimp only
  split
  · exact same
  · unfold KernelData.destroyKvmVm
    split <;> first | exact same | split <;> exact same

theorem TtyKept.driver {ctx last : Context} {space : AddressSpaceId}
    (ran : (Driver.releaseUnheld space).run ctx = .ok ((),last)) :
    TtyKept ctx.kernel last.kernel := by
  unfold Driver.releaseUnheld Kvm.releaseUnheld at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  simp only [bind, Except.bind] at ran
  split at ran
  · contradiction
  · rename_i pair parsed
    cases ran
    exact .of_ttys (release_ttys ctx.kernel space (fun id => !pair.1.contains id))

private theorem HandlerEffect.driver {nr raw k} {ctx last : Context} {space : AddressSpaceId}
    (h : HandlerEffect nr raw k ctx.kernel)
    (ran : (Driver.releaseUnheld space).run ctx = .ok ((),last)) : HandlerEffect nr raw k last.kernel := by
  refine ⟨fun safe => (h.tty safe).trans (TtyKept.driver ran), fun sealed nk alive => ?_⟩
  by_cases row : footprint nr = {}
  · rw [row]
    exact .empty _ _
  · have same := Files.driver_tasks ran
    have mid := h.tables sealed nk (by simpa only [KernelData.task?, same] using alive)
    have skip := VM.releaseUnheld_run_of_allKvmReferenced space ctx (mid.noKvm row).allKvmReferenced
    change Kvm.releaseUnheld space ctx = _ at ran
    rw [skip] at ran
    cases ran
    exact mid

/-- What the dispatch of a call keeps. The tty projection is for a call in the reply census. The
tables projection is stated for every number: outside the census the footprint is empty and
claims nothing (`footprint_outside`). -/
structure DispatchEffect (nr : Nat) (args : RawArguments) (k u : KernelData) : Prop where
  tty : nr ∈ gateReplyNumbers → RawNoTtyWrite nr args k → TtyKept k u
  tables : FilePagesSealed k → VM.NoKvm k → (∃ t, u.task? pid1 = some t ∧ t.exitWork = none) →
    HandlerTables (footprint nr) k u

/-- The catalog handler of a census call and the subsequent driver sweep preserve the same
observations. -/
theorem CatalogHandlerFrames.census (all : CatalogHandlerFrames) {k nr raw answers cpu result}
    (mem : nr.toNat ∈ gateReplyNumbers)
    (ran : Syscalls.execute k nr raw answers cpu = .ok result) :
    HandlerEffect nr.toNat raw k result.kernel := by
  unfold Syscalls.execute at ran
  cases route : catalog.lookup nr with
  | none => rw [route] at ran; contradiction
  | some handler =>
    rw [route] at ran
    obtain ⟨last, whole, kernel⟩ := Walk.runOutcome_ok ran
    rw [kernel]
    unfold withDriverReleaseOnReturn at whole
    obtain ⟨out, mid, body, tail⟩ := run_bind_ok whole
    have h := all nr handler mem route raw body
    dsimp only at tail
    split at tail
    · obtain ⟨_, ctx, read, release⟩ := run_bind_ok tail
      obtain ⟨rfl, _⟩ := run_getCurrentTask read
      obtain ⟨⟨⟩, after, sweep, done_⟩ := run_bind_ok release
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj done_)
      exact h.driver sweep
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj tail)
      exact h

/-- The dispatch of any call, from the frames of the census handlers. -/
theorem CatalogHandlerFrames.execute (all : CatalogHandlerFrames) {k nr raw answers cpu result}
    (ran : Syscalls.execute k nr raw answers cpu = .ok result) :
    DispatchEffect nr.toNat raw k result.kernel := by
  by_cases mem : nr.toNat ∈ gateReplyNumbers
  · have h := all.census mem ran
    exact ⟨fun _ => h.tty, h.tables⟩
  · exact ⟨fun yes => absurd yes mem, fun _ _ _ => footprint_outside mem ▸ .empty _ _⟩

end ProvableZdr.Gate.Proof.Quiet
