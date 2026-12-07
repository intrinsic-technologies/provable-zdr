import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.SealOpen
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.SealedNoKvm

/-! # An `open` that neither creates nor truncates keeps the files

`SN` for `open` (2) whose request has neither `O_CREAT` nor `O_TRUNC`. Its only
lasting effect is `Open.effect`: a lookup can be `creatable` only for a creating request
(`creates_of_creatable`), and a truncation failure needs `O_TRUNC`, so the effect installs a
description of an existing file and leaves the tree, the backing store and the spaces. The
description is no KVM object while no inode is the KVM device (`NoKvmDevice`), which the walk
carries: `SNd k u` is `SN k u` and `NoKvmDevice u` from `NoKvmDevice k`. -/

set_option linter.ambiguousOpen false

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Sub.CatalogFrames

/-- `SN`, and no KVM device inode, from a kernel with none. -/
def SNd (k u : KernelData) : Prop := NoKvmDevice k → SN k u ∧ NoKvmDevice u

theorem SNd.refl (k : KernelData) : SNd k k := fun d => ⟨SN.refl k, d⟩

theorem SNd.trans {a b c : KernelData} (ab : SNd a b) (bc : SNd b c) : SNd a c := fun d =>
  let ⟨x, d'⟩ := ab d
  let ⟨y, d''⟩ := bc d'
  ⟨x.trans y, d''⟩

instance : Pre SNd := ⟨SNd.refl, SNd.trans⟩

/-- A lookup is `creatable` only for a request with `O_CREAT`. -/
theorem creates_of_creatable {k : KernelData} {rs : Files.Open.Resources} {req : Files.Open.Request}
    {path : List UInt8} {parent : FileId} {name : List UInt8} {md : FileMetadata}
    (h : Files.Open.lookup k rs req path = .creatable parent name md) : req.creates = true := by
  unfold Files.Open.lookup at h
  split at h <;> try cases h
  split at h <;> try cases h
  cases hres : k.fileSystem.resolveFrom _ rs.credentials path req.finalComponentPolicy with
  | error e => rw [hres] at h; cases e <;> cases h
  | gap _ => rw [hres] at h; cases h
  | found f m =>
    rw [hres] at h; dsimp only at h
    repeat' first | cases h | split at h
  | absent _ _ =>
    rw [hres] at h; dsimp only at h
    split at h
    · cases h
    · rename_i hc; simpa using hc

/-- The effect of an `open` that neither creates nor truncates. -/
theorem sn_openEffect (k : KernelData) (rs : Files.Open.Resources) (req : Files.Open.Request)
    (choice : Files.Open.Choice k rs req) (nc : req.creates = false)
    (nt : req.flags &&& Files.OpenFlags.O_TRUNC = 0) (dev : NoKvmDevice k) :
    SN k (Files.Open.effect k rs req choice).kernel ∧
      NoKvmDevice (Files.Open.effect k rs req choice).kernel := by
  have noTrunc : ∀ d, req.truncates d = false := by
    intro d; simp [Files.Open.Request.truncates, nt]
  cases choice with
  | openedExisting res path cop file md hlookup hafter target openedK hopen =>
    obtain ⟨rfl, hnotKvm⟩ := NoKvmDevice.openTarget dev (NoKvmDevice.openLookup_found hlookup) hopen
    simp only [Files.Open.effect]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| delta $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| delta $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.installOpen))))
    simp only [noTrunc, Bool.false_and, Bool.false_eq_true, ite_false]
    exact ⟨SN.of_files rfl rfl rfl (fun free => noKvm_installOpenFile free _ _ _ _ hnotKvm),
      NoKvmDevice.of_sameMetadata rfl dev⟩
  | created res path cop parent name pmd hlookup inode hfresh =>
    rw [creates_of_creatable hlookup] at nc; cases nc
  | failed err why =>
    cases why with
    | createdAfterLookup _ _ _ _ _ _ hlookup _ _ _ _ =>
      rw [creates_of_creatable hlookup] at nc; cases nc
    | truncation _ _ _ _ _ _ requested _ _ _ =>
      rw [noTrunc] at requested; cases requested
    | _ => exact ⟨SN.refl _, dev⟩

theorem From.openApplySNd {k x : KernelData} {rs : Files.Open.Resources} {req : Files.Open.Request}
    (choice : Files.Open.Choice x rs req) (h : SNd k x) (nc : req.creates = false)
    (nt : req.flags &&& Files.OpenFlags.O_TRUNC = 0) :
    Walk.From SNd k (applyEffect (Files.Open.effect x rs req choice)) := by
  unfold applyEffect
  refine Walk.From.seq (Walk.From.setKernel ?_) (fun _ => Walk.From.ret _)
  intro d
  obtain ⟨a, dx⟩ := h d
  obtain ⟨b, du⟩ := sn_openEffect x rs req choice nc nt dx
  exact ⟨a.trans b, du⟩

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "applyEffect"; exact From.openApplySNd _ (by assumption) (by assumption) (by assumption)))

set_option maxHeartbeats 3000000 in
/-- `open` with neither `O_CREAT` nor `O_TRUNC` in its normalized flags. -/
theorem snd_openExecute (a : Files.Open.Arguments) (nc : a.toRequest.creates = false)
    (nt : a.toRequest.flags &&& Files.OpenFlags.O_TRUNC = 0) : Walk.Act SNd (Files.Open.execute a) :=
  Walk.Act.of_from fun _ => by
    unfold Files.Open.execute Files.Open.Request.execute
    repeat' hwalk
    all_goals
      rintro source last value prior ⟨⟩
      exact prior

/-- The catalog's `open` row, around stack growth and the return. -/
theorem snd_openRow (raw : RawArguments)
    (nc : (Files.Open.Arguments.decode raw).toRequest.creates = false)
    (nt : (Files.Open.Arguments.decode raw).toRequest.flags &&& Files.OpenFlags.O_TRUNC = 0) :
    Walk.Act SNd (Handler.returning (fun raw =>
      growingStacks (Files.Open.execute (Files.Open.Arguments.decode raw))) raw) := by
  unfold Handler.returning
  refine Walk.Act.of_from (R := SNd) fun _ => Walk.From.map _ ?_
  refine from_growingAt (R := SNd) (fun k' id start count a stack hit => fun d =>
    ⟨SN.growAt k' id start count a stack hit, NoKvmDevice.grow d⟩) ?_
  exact Walk.From.of_act (snd_openExecute _ nc nt)

/-- The normalized flags of `open` from the raw flags PID 1 and the engine pass. -/
theorem openFlags_ok {raw : RawArguments} (flags : raw.arg2.toNat ∈ [0x80000, 0x80002, 0x8000]) :
    (Files.Open.Arguments.decode raw).toRequest.creates = false ∧
      (Files.Open.Arguments.decode raw).toRequest.flags &&& Files.OpenFlags.O_TRUNC = 0 := by
  have h : raw.arg2 = 0x80000 ∨ raw.arg2 = 0x80002 ∨ raw.arg2 = 0x8000 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at flags
    rcases flags with h | h | h
    · exact .inl (BitVec.eq_of_toNat_eq h)
    · exact .inr (.inl (BitVec.eq_of_toNat_eq h))
    · exact .inr (.inr (BitVec.eq_of_toNat_eq h))
  let req (v : BitVec 64) := (⟨0, v, 0⟩ : Files.Open.Arguments).toRequest
  change (req raw.arg2).creates = false ∧ (req raw.arg2).flags &&& Files.OpenFlags.O_TRUNC = 0
  rcases h with h | h | h <;> rw [h] <;> decide +kernel

end ProvableZdr.Gate.Proof.Quiet.Handlers
