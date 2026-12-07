import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorAllocation
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorBacked
import ProvableZdr.Gate.Proof.Machine.ProcessOpen
import ProvableZdr.Gate.Proof.Machine.ChildOpen

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

private theorem reserved_install {k m : KernelData} {rs : Open.Resources}
    (previous : EntriesKept k m) (lookup : k.fileTable? rs.fileTableId = some rs.fileTable)
    (res : DescriptorReservation rs.fileTable rs.descriptorLimit 0) (f : OpenFile) (flag : Bool) :
    EntriesKept k (m.installOpenFile rs.fileTableId res.descriptor f flag) := by
  intro id fd e src
  apply AllocationRows.install_entry f flag _ (previous id fd e src)
  by_cases same : id = rs.fileTableId
  · right
    subst id
    rintro rfl
    obtain ⟨t, was, slot, _⟩ := src
    cases Option.some.inj (was.symm.trans lookup)
    have vacant := (lowestFree_spec res.lowest).1
    simp only [FileTable.occupied, slot, Option.isSome_some, Bool.true_or] at vacant
    contradiction
  · exact .inl same

private theorem fs {k m : KernelData} (h : DescriptorOps k m) (files : FileSystem) (backing := m.backing) :
    DescriptorOps k {m with fileSystem := files, backing} := h.trans (.same h.free)

private theorem truncateContents {k m} (h : DescriptorOps k m) (file size) :
    DescriptorOps k (m.truncateFileContents file size) := by
  unfold KernelData.truncateFileContents
  split <;> first | exact h | exact (fs h _ _).syncFile _

private theorem truncateFile {k m} (h : DescriptorOps k m) (file size cred) :
    DescriptorOps k (m.truncateFile file size cred) := by
  unfold KernelData.truncateFile
  split <;> first | exact h | exact fs (truncateContents h _ _) _

local macro "openTruncate" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))

private theorem truncateOpen {k} (h : VM.NoKvm k) (rs file md req) :
    EntriesKept k (openTruncate k rs file md req) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
  split <;> first | exact .refl _ | exact (truncateFile (.refl h) ..).entries

private theorem open_effect_rows {k rs req} (free : VM.NoKvm k) (tab : k.fileTable? rs.fileTableId = some rs.fileTable)
    (choice : Open.Choice k rs req) : EntriesKept k (Open.effect k rs req choice).kernel ∧
      (AllEntriesBacked k → AllEntriesBacked (Open.effect k rs req choice).kernel) := by
  cases choice with
  | openedExisting res _ _ file md _ _ target next got =>
    obtain rfl := Files.open_target_kernel got
    have kept := truncateOpen free rs file md req
    refine ⟨reserved_install kept tab res _ _, fun b => AllEntriesBacked.install ?_ _ _ _ _⟩
    apply b.of_rows _ kept
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
    split <;> first | exact .refl _ | exact .of_eq (Opens.Quiet.truncate ..).tables
  | created res _ _ parent name md _ inode _ =>
    exact ⟨reserved_install (EntriesKept.same rfl rfl) tab res _ _, fun b => AllEntriesBacked.install (b.same rfl rfl) _ _ _ _⟩
  | failed err why =>
    cases why <;> first | exact ⟨EntriesKept.same rfl rfl, fun b => b.same rfl rfl⟩ | skip
    case truncation st =>
      cases st <;> first | exact ⟨EntriesKept.same rfl rfl, fun b => b.same rfl rfl⟩ | skip
      exact ⟨(truncateContents (.refl free) ..).entries, fun b =>
        b.of_rows (.of_eq (Opens.Quiet.truncateContents ..).tables) (truncateContents (.refl free) ..).entries⟩

/-- The lowest-free reservation of a successful open is disjoint from every source slot.
This also covers partial truncation and creation on a negative return. -/
theorem open_descriptor_result {s : KernelState} {raw answers r} (mi : MachineInv s)
    (ran : Syscalls.execute s.external 2 raw answers (Engine.cpuInfo P) = .ok r) (exec : Tid → Prop) :
    EngineDescriptorFrame s r.kernel exec ∧ (AllEntriesBacked s.external → AllEntriesBacked r.kernel) := by
  have which : catalog.lookup 2 = some (Handler.returning fun a => growingStacks (Open.execute (.decode a))) := rfl
  obtain ⟨_, last, space, post, body, _, sweep, result⟩ := Files.dispatch_return which ran
  change Kvm.releaseUnheld space last = .ok ((), post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ (Procs.OpenCall.body_referenced mi body)] at sweep
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  let Rows (k : KernelData) := AllocationRows (fun _ => True) s.external k ∧ (AllEntriesBacked s.external → AllEntriesBacked k)
  suffices rows : Rows last.kernel from ⟨(result ▸ rows.1).engine (fun _ _ _ _ _ => trivial) exec, result ▸ rows.2⟩
  apply Installs.retry_fields (P := fun k => Rows k ∧ VM.NoKvm k) (Q := Rows) _ _
    ⟨⟨AllocationRows.refl _ _, id⟩, mi.pid1.noKvm⟩ body
  · intro k id a n p kind h
    refine ⟨⟨h.1.1.grow .., fun b => (h.1.2 b).grow id a n p kind⟩, ?_⟩
    unfold StackGrowth.grow
    split <;> exact ⟨h.2.files, h.2.vms⟩
  · intro ctx l v h inner
    obtain ⟨rs, choice, ⟨m, read⟩, actual, _⟩ := Files.open_run_effect (request := (Open.Arguments.decode raw).toRequest) inner
    obtain ⟨_, t, cur, _, id, _, tab, _⟩ := Files.open_resources_of_ok read
    have lookup : ctx.kernel.fileTable? rs.fileTableId = some rs.fileTable := by
      rw [id]; simpa only [KernelData.currentFileTable?, cur, Option.bind_some] using tab
    rw [actual]
    obtain ⟨entries, backed⟩ := open_effect_rows h.2 lookup choice
    refine ⟨h.1.1.trans ?_, fun b => backed (h.1.2 b)⟩
    rcases Opens.effect_shape choice with quiet | ⟨m, fd, target, quiet, eq⟩
    · exact ⟨quiet.current, quiet.tasks, quiet.exe, fun _ _ => entries _⟩
    · rw [eq] at entries ⊢
      exact ⟨quiet.current, quiet.tasks, quiet.exe, fun _ _ => entries _⟩

theorem engine_descriptor_open {s : KernelState} {raw answers r} (mi : MachineInv s)
    (ran : Syscalls.execute s.external 2 raw answers (Engine.cpuInfo P) = .ok r) (exec : Tid → Prop) :
    EngineDescriptorFrame s r.kernel exec :=
  (open_descriptor_result mi ran exec).1

end ProvableZdr.Gate.Proof.KernelFrame
