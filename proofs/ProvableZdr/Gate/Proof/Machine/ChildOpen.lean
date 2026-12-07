import ProvableZdr.Gate.Proof.Machine.ChildForkFields
import ProvableZdr.Gate.Proof.Files.OpenExecution

/-! # `open` and the child fields

`Files.open_run_effect` names the kernel an accepted `open` commits: `Open.effect` of the choice
the reply selects. Whatever the choice, the effect changes the filesystem only, and then installs
at most one new description under one new descriptor of the caller's table. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files

namespace Opens

theorem Quiet.truncateContents (k : KernelData) (file : FileId) (size : Nat) :
    Quiet k (k.truncateFileContents file size) := by
  unfold KernelData.truncateFileContents
  split
  · exact .refl _
  · exact (Quiet.same : Quiet k _).trans (Handlers.syncFile _ file)

theorem Quiet.truncate (k : KernelData) (file : FileId) (size : Nat) (credentials : Credentials) :
    Quiet k (k.truncateFile file size credentials) := by
  unfold KernelData.truncateFile
  split
  · exact .refl _
  · exact (Quiet.truncateContents k file size).trans Quiet.same

theorem device_source {k : KernelData} {file : FileId} {dev driver result}
    (ok : k.openDevice file dev = .ok (driver, result)) : result = k := by
  unfold KernelData.openDevice at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i registered _
  cases registered <;> simp only [Driver.open] at ok
  all_goals repeat' first | contradiction | (cases ok; rfl) | split at ok

/-- Resolving the target of an existing file changes no kernel state: the file itself, or the
driver object of a device node. -/
theorem opened_source {k : KernelData} {req : Open.Request} {file : FileId} {md : FileMetadata}
    {target : OpenTarget} {next : KernelData}
    (got : Open.openTarget k req file md = .ok (target, next)) :
    next = k ∧ (target = .file file ∨ ∃ d, target = .driver d) := by
  unfold Open.openTarget at got
  have ordinary (eq : (OpenTarget.file file, k) = (target, next)) :
      next = k ∧ (target = .file file ∨ ∃ d, target = .driver d) := by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact ⟨rfl, .inl rfl⟩
  split at got
  · exact ordinary (Except.ok.inj got)
  · cases kind : md.kind <;> simp only [kind] at got <;>
      first | exact ordinary (Except.ok.inj got) | contradiction | skip
    rename_i dev
    -- lean-x86: `openDevice` takes no flags; `openTarget` maps its driver file.
    cases opened : k.openDevice file dev with
    | error e => rw [opened] at got; contradiction
    | ok v =>
      obtain ⟨driver, result⟩ := v
      rw [opened] at got
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj got)
      exact ⟨device_source opened, .inr ⟨_, rfl⟩⟩

/-- The kernel an `open` commits: the one it had up to a quiet change, or that with one new
description installed in the caller's table. An existing file's description is the file or a
driver object. -/
theorem effect_shape {k : KernelData} {rs : Open.Resources} {req : Open.Request}
    (choice : Open.Choice k rs req) :
    Quiet k (Open.effect k rs req choice).kernel ∨
      ∃ mid fd target, Quiet k mid ∧
        (Open.effect k rs req choice).kernel = mid.installOpenFile rs.fileTableId fd
          { target := target, offset := 0, status := Open.openStatus req.flags }
          (req.flags &&& OpenFlags.O_CLOEXEC != 0) := by
  cases choice with
  | openedExisting reservation _ _ file md _ _ target next got =>
    obtain ⟨rfl, _⟩ := opened_source got
    right
    simp only [Open.effect]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.installOpen))))
    split
    · exact ⟨_, _, _, Quiet.truncate next file 0 rs.credentials, rfl⟩
    · exact ⟨_, _, _, .refl _, rfl⟩
  | created reservation _ _ parent name parentMetadata _ inode _ =>
    right
    simp only [Open.effect]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.create))))
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.installOpen))))
    exact ⟨_, _, _, (Quiet.same : Quiet k _), rfl⟩
  | failed err why =>
    left
    simp only [Open.effect]
    cases why <;> first
      | exact Quiet.refl _
      | exact (Quiet.same : Quiet k _)
      | skip
    all_goals first
      | exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, .of_eq rfl⟩
      | (rename_i state
         cases state <;> first
          | exact Quiet.refl _
          | exact Quiet.truncateContents k _ 0)

theorem cloexec_bit (z : BitVec 32) : (z &&& OpenFlags.O_CLOEXEC != 0) = z.toNat.testBit 19 := by
  have value : (z &&& OpenFlags.O_CLOEXEC).toNat = z.toNat &&& 2 ^ 19 := by
    rw [BitVec.toNat_and]
    rfl
  cases bit : z.toNat.testBit 19 with
  | false =>
    have zero : z &&& OpenFlags.O_CLOEXEC = 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [value]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow]
      by_cases at19 : 19 = i
      · subst at19
        rw [bit]
        simp
      · simp [at19]
    simp [zero]
  | true =>
    have nonzero : z &&& OpenFlags.O_CLOEXEC ≠ 0 := by
      intro eq
      have set : (z.toNat &&& 2 ^ 19).testBit 19 = true := by
        rw [Nat.testBit_and, bit, Nat.testBit_two_pow_self]
        rfl
      rw [← value, eq] at set
      simp at set
    simpa using nonzero

theorem build_cloexec (d : Int) (p a m : BitVec 64)
    (set : a.setWidth 32 &&& OpenFlags.O_CLOEXEC ≠ 0) :
    ((Open.Request.build d p a m).flags &&& OpenFlags.O_CLOEXEC != 0) = true := by
  have given : (a.setWidth 32).toNat.testBit 19 = true := by
    rw [← cloexec_bit]
    simpa using set
  have valid : Open.validFlags.toNat.testBit 19 = true := by decide
  have path : (privconst% LinuxUser.Syscalls.Files.Open
      LinuxUser.Syscalls.Files.Open.pathFlags).toNat.testBit 19 = true := by decide
  have large : OpenFlags.O_LARGEFILE.toNat.testBit 19 = false := by decide
  rw [cloexec_bit]
  simp only [Open.Request.build, BitVec.ofNat_toNat]
  generalize BitVec.setWidth 32 a = y at given ⊢
  repeat' split
  all_goals
    simp [BitVec.toNat_and, BitVec.toNat_or, Nat.testBit_and, Nat.testBit_or, given, valid, path]

/-- `open` by PID 1 with `O_CLOEXEC`: the fields hold after it. The effect is quiet up to one new
description under a close-on-exec descriptor of PID 1's table. -/
theorem init_fields {s : KernelState} {raw : RawArguments} {answers cpu r} {task : Task}
    (start : Fields s s.external) (current : s.external.current = some pid1)
    (found : s.external.task? pid1 = some task)
    (cloexec : raw.arg2.setWidth 32 &&& OpenFlags.O_CLOEXEC ≠ 0)
    (ran : Syscalls.execute s.external 2 raw answers cpu = .ok r) :
    Fields s r.kernel ∧ Walk.NoRestore r.outcome := by
  refine Walk.dispatch_fields (s := s) (handler := Handler.returning fun raw =>
    growingStacks (Open.execute (Open.Arguments.decode raw))) rfl (fun body => ?_) ran
  obtain ⟨v, inner, good⟩ := Walk.returning_run body
  refine ⟨?_, good⟩
  refine Installs.retry_fields
    (P := fun g => Fields s g ∧ g.current = some pid1 ∧ g.task? pid1 = some task) (Q := Fields s)
    (fun g id first count permissions kind held => ?_) (fun {ctx l w} held ran' => ?_)
    ⟨start, current, found⟩ inner
  · have grown := Quiet.grow g id first count permissions kind
    refine ⟨held.1.handled (.of_quiet grown), grown.current.trans held.2.1, ?_⟩
    simp only [KernelData.task?, grown.tasks]
    exact held.2.2
  · obtain ⟨rs, choice, ⟨mid, read⟩, actual, _⟩ :=
      Files.open_run_effect (request := (Open.Arguments.decode raw).toRequest) ran'
    obtain ⟨_, t, cur, _, tableId, _⟩ := Files.open_resources_of_ok read
    obtain rfl : task = t := by
      simpa [KernelData.currentTask?, held.2.1, held.2.2] using cur
    rw [actual]
    rcases effect_shape choice with quiet | ⟨between, fd, target, quiet, eq⟩
    · exact held.1.handled (.of_quiet quiet)
    · have bit : ((Open.Arguments.decode raw).toRequest.flags &&& OpenFlags.O_CLOEXEC != 0) =
          true := build_cloexec _ _ _ _ cloexec
      rw [eq, tableId, bit]
      refine Installs.Fields.installed (held.1.handled (.of_quiet quiet)) ?_ fd _
      simp only [KernelData.task?, quiet.tasks]
      exact held.2.2

/-- `open` by any caller keeps PID 1's saved context and leaves the kernel ready for default
delivery: the effect changes no task and no group. -/
theorem kept {k : KernelData} {raw : RawArguments} {answers cpu r}
    (ready : Files.DeliveryReady k) (ran : Syscalls.execute k 2 raw answers cpu = .ok r) :
    (Coverage.Kept k r.kernel ∧ Files.DeliveryReady r.kernel) ∧ Walk.NoRestore r.outcome := by
  have quietly {a b : KernelData} (held : Coverage.Kept k a ∧ Files.DeliveryReady a)
      (quiet : Quiet a b) : Coverage.Kept k b ∧ Files.DeliveryReady b :=
    ⟨held.1.trans quiet.covered, (Handled.of_quiet quiet).ready held.2⟩
  refine Walk.dispatch_rel (R := fun g => Coverage.Kept k g ∧ Files.DeliveryReady g)
    (handler := Handler.returning fun raw =>
      growingStacks (Open.execute (Open.Arguments.decode raw))) rfl (fun body => ?_)
    (fun held quiet => quietly held quiet) ran
  obtain ⟨v, inner, good⟩ := Walk.returning_run body
  refine ⟨?_, good⟩
  refine Installs.retry_fields (P := fun g => Coverage.Kept k g ∧ Files.DeliveryReady g)
    (Q := fun g => Coverage.Kept k g ∧ Files.DeliveryReady g)
    (fun g id first count permissions kind held =>
      quietly held (Quiet.grow g id first count permissions kind))
    (fun {ctx l w} held ran' => ?_) ⟨.refl k, ready⟩ inner
  obtain ⟨rs, choice, _, actual, _⟩ :=
    Files.open_run_effect (request := (Open.Arguments.decode raw).toRequest) ran'
  rw [actual]
  rcases effect_shape choice with quiet | ⟨between, fd, target, quiet, eq⟩
  · exact quietly held quiet
  · rw [eq]
    obtain ⟨saved, deliver⟩ := quietly held quiet
    exact ⟨saved.trans (Coverage.Kept.same rfl rfl), ⟨deliver.root, deliver.init, deliver.actions⟩⟩

end Opens

end ProvableZdr.Gate.Proof
