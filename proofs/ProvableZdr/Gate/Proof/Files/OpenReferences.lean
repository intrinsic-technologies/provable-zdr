import ProvableZdr.Gate.Proof.Files.ResolvedFile
import ProvableZdr.Gate.Proof.Files.Truncate
import ProvableZdr.Gate.Proof.Files.StackReferences

namespace ProvableZdr.Gate.Proof.Files
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

private theorem device_source {k : KernelData} {file dev driver result}
    (ok : k.openDevice file dev = .ok (driver,result)) :
    result = k ∧ driver.node? = some file := by
  unfold KernelData.openDevice at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i registered _
  cases registered <;> simp only [Driver.open] at ok
  all_goals repeat' first | contradiction | (cases ok; exact ⟨rfl,rfl⟩) | split at ok

private theorem opened_source {k req file md target next}
    (got : Open.openTarget k req file md = .ok (target,next)) :
    next = k ∧ (target = .file file ∨ ∃ d, target = .driver d ∧ d.node? = some file) := by
  unfold Open.openTarget at got
  have ordinary (eq : (OpenTarget.file file,k) = (target,next)) :
      next = k ∧ (target = .file file ∨ ∃ d, target = .driver d ∧ d.node? = some file) := by
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨rfl,.inl rfl⟩
  split at got
  · exact ordinary (Except.ok.inj got)
  · cases kind : md.kind <;> simp only [kind] at got <;>
      first | exact ordinary (Except.ok.inj got) | contradiction | skip
    rename_i dev
    cases d : k.openDevice file dev with
    | error e => rw [d] at got; cases got
    | ok v =>
      obtain ⟨driver,result⟩ := v
      rw [d] at got
      simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at got
      obtain ⟨rfl,rfl⟩ := got
      obtain ⟨rfl,src⟩ := device_source d
      exact ⟨rfl,.inr ⟨_,rfl,src⟩⟩

/-- Opening a device node can create a KVM system description. VM and vCPU
descriptions are created by ioctls on a KVM description. -/
theorem open_target_no_guest {k req file md target next}
    (got : Open.openTarget k req file md = .ok (target,next)) {o : Kvm.Object}
    (driver : target = .driver (.kvm o)) : o.isVmOrVcpu = false := by
  obtain ⟨_, ordinary | ⟨d, eq, node⟩⟩ := opened_source got
  · rw [ordinary] at driver
    contradiction
  · cases driver
    cases eq
    cases o <;> first | rfl | contradiction

/-- Resolving an existing file or opening a supported device leaves the
source kernel available to the truncation and descriptor installation. -/
theorem open_target_kernel {k req file md target next}
    (got : Open.openTarget k req file md = .ok (target,next)) : next = k :=
  (opened_source got).1

private theorem existing_bound {k rs request path file md n} (old : BoundedReferences n k)
    (found : Open.lookup k rs request path = .existing file md) : file < n := by
  apply old.tree.metaKeys
  rw [Std.TreeMap.mem_keys,Std.TreeMap.mem_iff_isSome_getElem?]
  exact Option.isSome_iff_exists.mpr ⟨_,lookup_existing found⟩

local macro "truncateOnOpen" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))

private theorem truncated {k n file} (old : BoundedReferences n k) (small : file < n)
    (rs md req) : BoundedReferences n (truncateOnOpen k rs file md req) ∧
    (truncateOnOpen k rs file md req).fileSystem.nextFile = k.fileSystem.nextFile := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
  split <;> first | exact ⟨old,rfl⟩ | exact truncate_references old small _ _

local macro "createdRefs" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Files.Allocate `ProvableZdr.Gate.Proof.Files.creation))

/-- The allocation cursor bounds all kernel file IDs after any open, for every
accepted choice, including late truncation failure and driver installation. -/
theorem open_effect_references {k rs req} (old : BoundedReferences k.fileSystem.nextFile k)
    (choice : Open.Choice k rs req) :
    let after := (Open.effect k rs req choice).kernel
    BoundedReferences after.fileSystem.nextFile after := by
  cases choice with
  | openedExisting reservation path copied file md found _ target next got =>
    obtain ⟨rfl,source⟩ := opened_source got
    have small := existing_bound old found
    obtain ⟨kept,cursor⟩ := truncated old small rs md req
    change BoundedReferences (truncateOnOpen next rs file md req).fileSystem.nextFile _
    rw [cursor]
    apply BoundedReferences.install kept
    rcases source with rfl | ⟨driver,rfl,node⟩
    · exact small
    · intro i named
      cases Option.some.inj (node.symm.trans named)
      exact small
  | created reservation path copied parent name md found inode fresh =>
    apply BoundedReferences.install (createdRefs old parent name _)
    exact Nat.lt_succ_self _
  | failed err why =>
    cases why <;> try exact old
    case createdAfterLookup => exact createdRefs old _ _ _
    case truncation st =>
      cases st <;> try exact old
      have small := existing_bound old ‹Open.lookup _ _ _ _ = .existing _ _›
      obtain ⟨kept,cursor⟩ := truncate_contents_references old small 0
      change BoundedReferences (KernelData.truncateFileContents _ _ 0).fileSystem.nextFile _
      rw [cursor]
      exact kept

theorem open_dispatch_body_references (req : Open.Request) {ctx next : Context} {value}
    (old : BoundedReferences ctx.kernel.fileSystem.nextFile ctx.kernel)
    (ran : (growingStacks req.execute).run ctx = .ok (value,next)) :
    BoundedReferences next.kernel.fileSystem.nextFile next.kernel := by
  apply growing_references _ _ old ran
  intro ctx next value prior run
  obtain ⟨rs,choice,_,eq,_⟩ := open_run_effect run
  rw [eq]
  exact open_effect_references prior choice

end ProvableZdr.Gate.Proof.Files
