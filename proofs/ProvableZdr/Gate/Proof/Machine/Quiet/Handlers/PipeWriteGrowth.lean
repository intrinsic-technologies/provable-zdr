import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWriteTargets
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeDispatch

/-! # `write` and `writev` grow only the pipe at their descriptor

A byte new to a pipe after a dispatched `write` (nr 1) or `writev` (nr 20) came through the
description that the call's descriptor names in the current file table, a description of that
pipe; after a one-byte `write` the handler returned 1 (`WriteGrowth`). -/

set_option linter.ambiguousOpen false

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- A byte new to pipe `id` from `k` to `u` came through the description at descriptor `fd` of
`k`'s current file table, which is a description of `id`; a one-byte request (`count`) that adds
it returned 1. -/
def WriteGrowth (k : KernelData) (fd : Nat) (count : Option (BitVec 64)) (u : KernelData)
    (out : Outcome) : Prop :=
  ∀ id b, b ∉ pbytes k id → b ∈ pbytes u id → ∃ table entry f,
    k.currentFileTable? = some table ∧ table.descriptors.get? fd = some entry ∧
    k.openFiles.openFiles.get? entry.openFileId = some f ∧ f.target = .pipe id ∧
    (count = some 1 → out = .returns 1)

theorem WriteGrowth.of_kept {k u : KernelData} {fd count out} (h : PipeKept k u) :
    WriteGrowth k fd count u out :=
  fun id b no yes => absurd (h id b yes) no

theorem WriteGrowth.of_same {k u : KernelData} {fd count out} (h : u = k) : WriteGrowth k fd count u out :=
  WriteGrowth.of_kept (h ▸ PipeKept.refl _)

/-- Transport along a kernel with the same file table, descriptions and pipes. -/
theorem WriteGrowth.transport {k k' u : KernelData} {fd count out}
    (tables : k'.currentFileTable? = k.currentFileTable?) (files : k'.openFiles = k.openFiles)
    (pipes : k'.pipes = k.pipes) (g : WriteGrowth k' fd count u out) : WriteGrowth k fd count u out := by
  intro id b no yes
  obtain ⟨table, entry, f, tab, found, opened, target, one⟩ := g id b (by rwa [pbytes_congr pipes]) yes
  exact ⟨table, entry, f, tables ▸ tab, found, files ▸ opened, target, one⟩

theorem WriteGrowth.of_post {k u : KernelData} {table : FileTable} (d : Files.DescriptorContext k table)
    {fd count out} (tab : k.currentFileTable? = some table) (fdEq : d.descriptor = fd)
    (post : WritePost (writePipe? d.openFile) count k u out) : WriteGrowth k fd count u out := by
  intro id b no yes
  obtain ⟨pipe, one⟩ := post id b no yes
  exact ⟨table, d.entry, d.openFile, tab, fdEq ▸ d.descriptorPresent, d.openFilePresent,
    writePipe?_eq pipe, one⟩

theorem descriptorContext_ctx {k : KernelData} {table : FileTable} {n : Nat} {ctx last : Context}
    {o : Option (Files.DescriptorContext k table)}
    (ran : (Files.descriptorContext? k table n).run ctx = .ok (o, last)) :
    last = ctx ∧ ∀ d, o = some d → d.descriptor = n := by
  unfold Files.descriptorContext? at ran
  split at ran
  · cases ran; exact ⟨rfl, fun _ h => by cases h⟩
  · split at ran
    · cases ran; exact ⟨rfl, fun _ h => by cases h⟩
    · cases ran; exact ⟨rfl, fun _ h => by cases h; rfl⟩

theorem reads_checkWrite {kernel : KernelData} {table : FileTable} (call : String)
    (d : Files.DescriptorContext kernel table) (b c : Nat) :
    ProvableZdr.Gate.Proof.Walk.Reads (Files.checkWrite call d b c) := by
  unfold Files.checkWrite Files.transferSupport; repeat' reads_step

theorem reads_checkWriteVector {kernel : KernelData} {table : FileTable} (call : String)
    (d : Files.DescriptorContext kernel table) :
    ProvableZdr.Gate.Proof.Walk.Reads (Files.checkWriteVector call d) := by
  unfold Files.checkWriteVector Files.transferSupport; repeat' reads_step

private theorem run_get_eq {ctx s c : Context} (h : (get : SysM Context).run ctx = .ok (s, c)) :
    s = ctx ∧ c = ctx := by
  have h' : (Except.ok (ctx, ctx) : Except Stop (Context × Context)) = .ok (s, c) := h
  cases h'
  exact ⟨rfl, rfl⟩

private theorem run_space {ctx last : Context} {space : AddressSpace}
    (ran : getAddressSpace.run ctx = .ok (space, last)) :
    last = ctx ∧ ctx.kernel.currentSpace? = some space := by
  unfold getAddressSpace at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  split at ran <;> cases ran
  exact ⟨rfl, by assumption⟩

/-- `write`'s handler body. -/
theorem writeExecute_growth (args : Files.Write.Arguments) {ctx last : Context} {out : Outcome}
    (ran : (Files.Write.execute args).run ctx = .ok (out, last)) :
    WriteGrowth ctx.kernel args.descriptor.toNat (some args.count) last.kernel out := by
  unfold Files.Write.execute at ran
  obtain ⟨s0, c0, g0, r0⟩ := run_bind_ok ran
  obtain ⟨rfl, rfl⟩ := run_get_eq g0
  obtain ⟨table, c1, g1, r1⟩ := run_bind_ok r0
  obtain ⟨rfl, tab⟩ := Transfers.run_getFileTable g1
  obtain ⟨space, c2, g2, r2⟩ := run_bind_ok r1
  obtain ⟨rfl, _⟩ := run_space g2
  obtain ⟨o, c3, g3, r3⟩ := run_bind_ok r2
  obtain ⟨rfl, fdEq⟩ := descriptorContext_ctx g3
  cases o with
  | none => cases r3; exact WriteGrowth.of_same rfl
  | some d =>
    obtain ⟨check, c4, g4, r4⟩ := run_bind_ok r3
    have same : c4.kernel = c3.kernel := reads_checkWrite _ _ _ _ g4
    cases check with
    | error v =>
      cases r4
      exact WriteGrowth.of_same same
    | ok access =>
      have post := fileOpsWrite_post d space _ _ access same r4
      rw [same] at post
      exact WriteGrowth.of_post d tab (fdEq d rfl) post

/-- `writev`'s handler body. -/
theorem writevExecute_growth (args : Files.Writev.Arguments) {ctx last : Context} {out : Outcome}
    (ran : (Files.Writev.execute args).run ctx = .ok (out, last)) :
    WriteGrowth ctx.kernel args.descriptor.toNat none last.kernel out := by
  unfold Files.Writev.execute at ran
  obtain ⟨s0, c0, g0, r0⟩ := run_bind_ok ran
  obtain ⟨rfl, rfl⟩ := run_get_eq g0
  obtain ⟨table, c1, g1, r1⟩ := run_bind_ok r0
  obtain ⟨rfl, tab⟩ := Transfers.run_getFileTable g1
  obtain ⟨space, c2, g2, r2⟩ := run_bind_ok r1
  obtain ⟨rfl, _⟩ := run_space g2
  obtain ⟨o, c3, g3, r3⟩ := run_bind_ok r2
  obtain ⟨rfl, fdEq⟩ := descriptorContext_ctx g3
  cases o with
  | none => cases r3; exact WriteGrowth.of_same rfl
  | some d =>
    obtain ⟨check, c4, g4, r4⟩ := run_bind_ok r3
    have same : c4.kernel = c3.kernel := reads_checkWriteVector _ _ g4
    cases check with
    | error v =>
      cases r4
      exact WriteGrowth.of_same same
    | ok access =>
      have post := fileOpsWritev_post d space _ _ access same r4
      rw [same] at post
      exact WriteGrowth.of_post d tab (fdEq d rfl) post

/-- The kernels a stack growth retry starts from keep the file tables, descriptions and pipes. -/
private def GrowthSame (k kk : KernelData) : Prop :=
  kk.currentFileTable? = k.currentFileTable? ∧ kk.openFiles = k.openFiles ∧ kk.pipes = k.pipes

private theorem growthSame_grow {k : KernelData} : ∀ kk id start count perm kind,
    GrowthSame k kk → GrowthSame k (StackGrowth.grow kk id start count perm kind) := by
  intro kk id start count perm kind held
  unfold StackGrowth.grow
  split <;> exact held

/-- A dispatched `write`. -/
theorem write_growth {k : KernelData} {raw : RawArguments} {answers cpu} {r : Syscalls.Result}
    (ran : Syscalls.execute k 1 raw answers cpu = .ok r) :
    WriteGrowth k (raw.arg1.setWidth 32).toNat (some raw.arg3) r.kernel r.outcome := by
  have atOne : catalog.lookup (1 : BitVec 64) =
      some (fun args => growingStacks (Files.Write.execute (.decode args))) := rfl
  obtain ⟨last, body, same⟩ := dispatch_run atOne ran
  have post := Contracts.Attempt.growing_stacks_post (Files.Write.execute (.decode raw)) (GrowthSame k)
    (fun out kk => WriteGrowth k (raw.arg1.setWidth 32).toNat (some raw.arg3) kk out)
    (fun source _ _ held exec => WriteGrowth.transport held.1 held.2.1 held.2.2 (writeExecute_growth _ exec))
    growthSame_grow (ctx := {kernel := k, answers, cpu}) ⟨rfl, rfl, rfl⟩ body
  intro id b no yes
  exact post id b no (by rwa [pbytes_congr same] at yes)

/-- A dispatched `writev`. -/
theorem writev_growth {k : KernelData} {raw : RawArguments} {answers cpu} {r : Syscalls.Result}
    (ran : Syscalls.execute k 20 raw answers cpu = .ok r) :
    WriteGrowth k (raw.arg1.setWidth 32).toNat none r.kernel r.outcome := by
  have atTwenty : catalog.lookup (20 : BitVec 64) =
      some (fun args => growingStacks (Files.Writev.execute (.decode args))) := rfl
  obtain ⟨last, body, same⟩ := dispatch_run atTwenty ran
  have post := Contracts.Attempt.growing_stacks_post (Files.Writev.execute (.decode raw)) (GrowthSame k)
    (fun out kk => WriteGrowth k (raw.arg1.setWidth 32).toNat none kk out)
    (fun source _ _ held exec => WriteGrowth.transport held.1 held.2.1 held.2.2 (writevExecute_growth _ exec))
    growthSame_grow (ctx := {kernel := k, answers, cpu}) ⟨rfl, rfl, rfl⟩ body
  intro id b no yes
  exact post id b no (by rwa [pbytes_congr same] at yes)

end ProvableZdr.Gate.Proof.Quiet.Handlers
