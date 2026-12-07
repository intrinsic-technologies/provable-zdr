import ProvableZdr.Gate.Proof.Machine.ChildTransfers

/-! # The `ioctl` leaf of the child reply cases

A reached task issues `ioctl` on two kinds of description only: PID 1 on the NSM device
(`Pid1NsmIoctl`) and the engine on its standard output, a pipe end (`argsOk`). The site hypothesis
`IoctlSite` names the kind of the descriptor in the call's first argument; the machine invariant
gives it. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

namespace Transfers
open Walk

/-- The NSM device or a pipe end. -/
def IoctlTarget (target : OpenTarget) : Prop :=
  (∃ node, target = .driver (.nsm node)) ∨ ∃ pipe, target = .pipe pipe

/-- Descriptor `fd` of the calling task, when open, names an `IoctlTarget`. -/
def IoctlSite (fd : DescriptorNumber) (k : KernelData) : Prop :=
  ∀ table entry file, k.currentFileTable? = some table →
    table.descriptors.get? fd = some entry →
    k.openFiles.openFiles.get? entry.openFileId = some file → IoctlTarget file.target

theorem IoctlSite.grow {fd : DescriptorNumber} {k : KernelData} (site : IoctlSite fd k)
    (id : AddressSpaceId) (start count : Nat) (permissions : AddressSpace.Permissions)
    (kind : AddressSpace.BackingKind) :
    IoctlSite fd (StackGrowth.grow k id start count permissions kind) := by
  unfold StackGrowth.grow
  split <;> exact site

/-- A handler body under a fact of the kernel that stack growth keeps. -/
theorem retry_with {P : KernelData → Prop} {body : SysM Outcome}
    (grows : ∀ k id start count permissions kind, P k →
      P (StackGrowth.grow k id start count permissions kind))
    (keep : ∀ {ctx last out}, P ctx.kernel → body.run ctx = .ok (out, last) →
      Handled ctx.kernel last.kernel ∧ NoRestore out)
    {ctx last : Context} {out : Outcome} (holds : P ctx.kernel)
    (ran : (growingStacks body).run ctx = .ok (out, last)) :
    Handled ctx.kernel last.kernel ∧ NoRestore out := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  generalize fuelEq : ctx.answers.length + 1 = fuel at ran
  generalize stateEq : ctx.kernel = state at ran holds ⊢
  generalize answersEq : ctx.answers = answers at ran
  clear fuelEq stateEq answersEq
  induction fuel generalizing state answers with
  | zero => contradiction
  | succ fuel ih =>
    conv at ran => lhs; whnf
    split at ran
    · dsimp only at ran
      split at ran
      · obtain ⟨handled, good⟩ := ih _ (grows _ _ _ _ _ _ holds) _ ran
        exact ⟨(Handled.of_quiet (Quiet.grow ..)).trans handled, good⟩
      · contradiction
    · rename_i val mid accepted
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
      exact keep holds accepted
    · contradiction

theorem run_descriptorContext {k : KernelData} {table : FileTable} {n : Nat} {ctx last : Context}
    {d : LinuxUser.Syscalls.Files.DescriptorContext k table}
    (ran : (LinuxUser.Syscalls.Files.descriptorContext? k table n).run ctx = .ok (some d, last)) :
    d.descriptor = n := by
  unfold LinuxUser.Syscalls.Files.descriptorContext? at ran
  split at ran
  · cases ran
  · split at ran
    · cases ran
    · cases ran
      rfl

/-- The NSM device's `ioctl`: the request is recorded and the reply's response copied out. -/
theorem nsmIoctl (command address : BitVec 64) : Action (Nsm.ioctl command address) := by
  unfold Nsm.ioctl Nsm.Choice.read
  repeat' first
    | with_reducible apply readBytes
    | with_reducible apply write
    | (with_reducible apply update; intro k; exact .of_quiet Quiet.same)
    | walk_step

/-- On a reached descriptor, an accepted ioctl returns directly or runs the
NSM command from the same kernel. -/
theorem ioctl_result (args : Ioctl.Arguments) {ctx last : Context} {out : Outcome}
    (site : IoctlSite args.descriptor.toNat ctx.kernel)
    (ran : (Ioctl.execute args).run ctx = .ok (out, last)) :
    ∃ value, out = .returns value ∧ (last.kernel = ctx.kernel ∨
      ∃ c : Context, c.kernel = ctx.kernel ∧ (Nsm.ioctl (args.request.setWidth 64) args.argument).run c = .ok (value, last)) := by
  unfold Ioctl.execute at ran
  have tail := run_get_bind ran
  clear ran
  dsimp only at tail
  obtain ⟨table, c1, tableRan, tail⟩ := run_bind_ok tail
  obtain ⟨same, found⟩ := run_getFileTable tableRan
  cases same
  obtain ⟨d, c2, dRan, tail⟩ := run_bind_ok tail
  have kept := Reads.descriptor _ _ _ dRan
  cases d with
  | none =>
    cases tail
    exact ⟨_, rfl, .inl kept⟩
  | some d =>
    have number := run_descriptorContext dRan
    have kind := site table d.entry d.openFile found (number ▸ d.descriptorPresent) d.openFilePresent
    dsimp only at tail
    unfold LinuxUser.Syscalls.Files.FileOperations.ioctl at tail
    rcases kind with ⟨node, eq⟩ | ⟨pipe, eq⟩
    · simp only [eq] at tail
      split at tail
      · cases tail; exact ⟨_, rfl, .inl kept⟩
      · change ((Outcome.returns <$> Nsm.ioctl _ _).run c2) = _ at tail
        rw [StateT.run_map] at tail
        cases body : (Nsm.ioctl (args.request.setWidth 64) args.argument).run c2 with
        | error e => rw [body] at tail; cases tail
        | ok p =>
          obtain ⟨v, mid⟩ := p
          rw [body] at tail
          cases tail
          exact ⟨v, rfl, .inr ⟨c2, kept, body⟩⟩
    · simp only [eq] at tail
      split at tail <;> cases tail
      exact ⟨_, rfl, .inl kept⟩

theorem ioctlBody (args : Ioctl.Arguments) {ctx last : Context} {out : Outcome}
    (site : IoctlSite args.descriptor.toNat ctx.kernel)
    (ran : (Ioctl.execute args).run ctx = .ok (out, last)) :
    Handled ctx.kernel last.kernel ∧ NoRestore out := by
  obtain ⟨value, rfl, same | ⟨c, before, body⟩⟩ := ioctl_result args site ran
  · rw [same]
    exact ⟨.refl _, fun _ _ => nofun, fun _ _ => nofun⟩
  · exact ⟨before ▸ nsmIoctl _ _ body, fun _ _ => nofun, fun _ _ => nofun⟩

end Transfers

namespace Handlers
open Walk Transfers

/-- `ioctl` (16), on the NSM device or a pipe end. -/
theorem ioctl {k raw answers cpu r} (site : IoctlSite (raw.arg1.setWidth 32).toNat k)
    (ran : Syscalls.execute k 16 raw answers cpu = .ok r) :
    Handled k r.kernel ∧ NoRestore r.outcome :=
  Yields.dispatch_at (handler := fun raw => growingStacks
      (Ioctl.execute (Ioctl.Arguments.decode raw))) rfl
    (fun body => retry_with (P := IoctlSite (raw.arg1.setWidth 32).toNat)
      (fun _ _ _ _ _ _ site => site.grow _ _ _ _ _) (fun site ran => ioctlBody _ site ran) site body)
    ran

end Handlers

end ProvableZdr.Gate.Proof
