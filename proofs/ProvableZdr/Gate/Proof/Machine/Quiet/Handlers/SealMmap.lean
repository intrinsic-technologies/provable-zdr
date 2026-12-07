import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.SealSpace

/-! # `SealKept` for `mmap`, anonymous or private

Every way an `mmap` ends changes the caller's space by the steps of `SealSpace`: a failure
leaves the kernel, splits regions at a fixed replacement's ends or unmaps its range; an
anonymous mapping maps fresh pages; a private file mapping maps a private file region whose
pages name no backing, then `syncFile` and the population copies. A shared file mapping would
add a shared region, so the call is private or anonymous (`MmapPriv`). The only driver with an
`mmap` method is a KVM vCPU, which `VM.NoKvm` rules out. -/

set_option linter.ambiguousOpen false

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Memory

set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

/-- The flags of an anonymous or private `mmap` (`Quiet.MmapPrivate` of the raw arguments). -/
def MmapPriv (a : Mmap.Arguments) : Prop := a.flags &&& 0x20 ≠ 0 ∨ a.flags &&& 0xf = 2

theorem sharesFile_false {a : Mmap.Arguments} (priv : MmapPriv a)
    (hf : Mmap.fileSupported a = true) : Mmap.sharesFile a = false := by
  rcases priv with h | h
  · simp [Mmap.fileSupported, Mmap.Arguments.hasFlag, Mmap.Arguments.MAP_ANONYMOUS] at hf
    exact absurd hf.1.1 h
  · rw [Mmap.sharesFile, Mmap.Arguments.mappingType, Mmap.Arguments.MAP_TYPE, h]
    decide

/-! ## The effects -/

theorem SealKept.mapFilePages (kernel : KernelData) (spaceId : AddressSpaceId)
    (a : Mmap.Arguments) (file : FileId) (address : Nat) (mayWrite : Bool)
    (populated : Mmap.PopulatedCount (Mmap.pagesWithinFile kernel file a))
    (hs : Mmap.sharesFile a = false) :
    SealKept kernel (Mmap.mapFilePages kernel spaceId a file address mayWrite populated) := by
  unfold Mmap.mapFilePages
  dsimp only
  refine SealKept.trans' (SealKept.modifySpace _ _ _ fun sp h => h.mapRegion _ _ _ ?_ ?_)
    (SealKept.trans' (seal_syncFile _ _) (SealKept.copyFilePages _ _ _ _))
  · simp only [Mmap.fileKind, hs, Bool.false_eq_true, ↓reduceIte]
    intro p w h
    cases h
  · intro o bp _ hb
    simp at hb

theorem SealKept.installFile (kernel : KernelData) (spaceId : AddressSpaceId)
    (a : Mmap.Arguments) (file : FileId) (address : Nat) (mayWrite : Bool)
    (populated : Mmap.PopulatedCount (Mmap.pagesWithinFile kernel file a))
    (hs : Mmap.sharesFile a = false) :
    SealKept kernel (Mmap.installFile kernel spaceId a file address mayWrite populated).kernel :=
  SealKept.mapFilePages kernel spaceId a file address mayWrite populated hs

/-- What a reply's choice does before a mapping: each failure keeps the seal. -/
theorem resolve_cases {α : Type} {space : AddressSpace} {minAddr : Nat}
    {a : Mmap.Arguments} {form : Mmap.Form} (kernel : KernelData) (spaceId : AddressSpaceId)
    (check : Nat → Option Errno) (fails : Syscalls.Effect → α) (selects : Nat → α)
    (choice : Mmap.Choice space minAddr a form) (P : α → Prop)
    (hf : ∀ e : Syscalls.Effect, SealKept kernel e.kernel → P (fails e)) (hs : ∀ n, P (selects n)) :
    P (choice.resolve kernel spaceId check fails selects) := by
  unfold Mmap.Choice.resolve
  split
  · dsimp only
    apply hf
    dsimp only [Syscalls.Effect.returning]
    split
    · exact SealKept.splitRange _ _ _ _
    · exact SealKept.refl _
  · split
    · exact hf _ (SealKept.refl _)
    · exact hs _
  · split
    · exact hf _ (SealKept.refl _)
    · exact hf _ (SealKept.unmapPages _ _ _ _)

theorem SealKept.mmapEffect (kernel : KernelData) (spaceId : AddressSpaceId) (space : AddressSpace)
    (a : Mmap.Arguments)
    (choice : Mmap.Choice space kernel.placementFloor a (Mmap.Form.ofAnonymous a)) :
    SealKept kernel (Mmap.effect kernel spaceId space a choice).kernel := by
  unfold Mmap.effect
  split
  · exact SealKept.refl _
  · refine resolve_cases (P := fun e : Syscalls.Effect => SealKept kernel e.kernel) kernel spaceId _ _ _
      choice (fun _ h => h) fun n => ?_
    unfold Mmap.install
    refine SealKept.mapFreshPages _ _ _ _ _ _ _ ?_
    split <;> (intro p w h; cases h)

theorem SealKept.selectFile (kernel : KernelData) (spaceId : AddressSpaceId)
    (space : AddressSpace) (a : Mmap.Arguments) (source : Mmap.Source)
    (choice : Mmap.Choice space kernel.placementFloor a
      (Mmap.Form.ofFile a source.waits (source.preUnmapRefused space kernel.capMmapFloor a)))
    {e : Syscalls.Effect} (h : Mmap.selectFile kernel spaceId space a source choice = .error e) :
    SealKept kernel e.kernel := by
  have resolved : ∀ {β : Type} (check : Nat → Option Errno) (selects : Nat → Except Syscalls.Effect β),
      (∀ n e', selects n = .error e' → SealKept kernel e'.kernel) →
      choice.resolve kernel spaceId check .error selects = .error e → SealKept kernel e.kernel :=
    fun check selects hs => resolve_cases (P := fun r => r = .error e → SealKept kernel e.kernel)
      kernel spaceId check .error selects choice
      (fun e' h' eq => by cases eq; exact h') (fun n eq => hs n e eq)
  unfold Mmap.selectFile at h
  cases source with
  | badDescriptor =>
    cases h
    exact SealKept.refl _
  | file f md o =>
    dsimp only at h
    exact resolved _ _ (fun n e' eq => by cases eq) h

theorem SealKept.driverResolve (kernel : KernelData) (spaceId : AddressSpaceId)
    {space : AddressSpace} {minAddr : Nat} {a : Mmap.Arguments} {form : Mmap.Form}
    (check : Nat → Option Errno) (v : BitVec 64) (choice : Mmap.Choice space minAddr a form) :
    SealKept kernel (choice.resolve kernel spaceId check id fun _ => Syscalls.Effect.returning v kernel).kernel :=
  resolve_cases (P := fun e : Syscalls.Effect => SealKept kernel e.kernel) kernel spaceId check _ _ choice
    (fun _ h => h) fun _ => SealKept.refl _

/-! ## The walk -/

theorem From.effApply {k x : KernelData} {e : Syscalls.Effect} (ok : SealKept x e.kernel)
    (h : SealKept k x) : Walk.From SealKept k (applyEffect e) := by
  unfold applyEffect
  exact Walk.From.seq (Walk.From.setKernel (SealKept.trans' h ok)) (fun _ => Walk.From.ret _)

theorem From.throw_bind {k : KernelData} {α β : Type} (err : Stop) (f : α → SysM β) :
    Walk.From SealKept k (throw err >>= f) := by
  intro ctx last v _ ran
  obtain ⟨x, mid, r1, _⟩ := Walk.run_bind_ok ran
  cases r1

/-- A driver's `mmap` method: with no KVM object, the descriptor is no vCPU, and the null and
NSM devices map nothing. -/
theorem From.driverMap {k kernel : KernelData} {table : FileTable}
    (descriptor : Files.DescriptorContext kernel table)
    {map : MappingRequest → SysM (Option DriverMapping)}
    (route : Files.FileOperations.mmapRoute descriptor = .method map) (hk : SealKept k kernel)
    (req : MappingRequest) {β : Type} (f : Option DriverMapping → SysM β)
    (hf : Walk.From SealKept k (f none)) : Walk.From SealKept k (map req >>= f) := by
  intro ctx last v prior ran
  obtain ⟨x, mid, r1, r2⟩ := Walk.run_bind_ok ran
  intro inv
  have nk := (hk inv).noKvm
  unfold Files.FileOperations.mmapRoute at route
  cases ht : descriptor.openFile.target with
  | driver d =>
    simp only [ht] at route
    cases route
    cases d with
    | kvm o => exact absurd ht (nk.files _ _ descriptor.openFilePresent o)
    | null n =>
      cases r1
      exact hf prior r2 inv
    | nsm n =>
      cases r1
      exact hf prior r2 inv
  -- lean-x86: a socket routes `mmap` to a gap (VSOCK model), like every other target.
  | _ => simp only [ht, reduceCtorEq] at route

open Lean Elab Tactic Meta in
/-- Fails unless the walk goal's operation is a bind whose first action applies a local. -/
elab "walk_bind_fvar" : tactic => do
  let ty := (← instantiateMVars (← getMainTarget)).consumeMData
  unless ty.getAppFn.isConstOf ``Walk.From do throwError "walk_bind_fvar: not a walk goal"
  let op := ty.appArg!.consumeMData
  unless op.isAppOfArity ``Bind.bind 6 do throwError "walk_bind_fvar: not a bind"
  unless (op.getArg! 4).consumeMData.getAppFn.isFVar do throwError "walk_bind_fvar: no local head"

/-- The seal of an `mmap` effect, from the walk's hypothesis at the kernel it was built from. -/
syntax "mmap_eff" : tactic
macro_rules | `(tactic| mmap_eff) => `(tactic| exact From.effApply (SealKept.refl _) (by assumption))
macro_rules | `(tactic| mmap_eff) => `(tactic| exact From.effApply (SealKept.driverResolve _ _ _ _ _) (by assumption))
macro_rules | `(tactic| mmap_eff) => `(tactic| exact From.effApply (SealKept.selectFile _ _ _ _ _ _ (by assumption)) (by assumption))
macro_rules | `(tactic| mmap_eff) => `(tactic| exact From.effApply (SealKept.installFile _ _ _ _ _ _ _ (by assumption)) (by assumption))
macro_rules | `(tactic| mmap_eff) => `(tactic| exact From.effApply (SealKept.mmapEffect _ _ _ _ _) (by assumption))

local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "applyEffect"; mmap_eff))

local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_bind_fvar; refine From.driverMap _ (by assumption) (by assumption) _ _ ?_))

theorem sk_populatedRead (a : Mmap.Arguments) (limit : Nat) :
    Walk.Act SealKept (Mmap.PopulatedCount.read a limit) := by
  refine Walk.Act.of_from fun _ => ?_
  unfold Mmap.PopulatedCount.read
  -- The body returns the subtype `PopulatedCount limit` unfolds to, inside an `if` and a `dite`
  -- at `PopulatedCount limit`, so the walk's reducible steps and `split` do not apply.
  apply Walk.From.branch
  · exact Walk.From.ret _
  · refine Walk.From.seq Walk.From.answer fun x => ?_
    split
    · apply Walk.From.dbranch
      · intro _
        exact Walk.From.ret _
      · intro _
        exact Walk.From.stop _
    · exact Walk.From.stop _

local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "PopulatedCount.read"; exact Walk.From.of_act (sk_populatedRead _ _)))

set_option maxHeartbeats 4000000 in
theorem sk_executeFile (a : Mmap.Arguments) (priv : MmapPriv a) :
    Walk.Act SealKept (Mmap.executeFile a) := by
  refine Walk.Act.of_from fun _ => ?_
  cases hf : Mmap.fileSupported a with
  | false =>
    unfold Mmap.executeFile
    simp only [hf, Bool.not_false, ite_true]
    first | exact From.throw_bind _ _ | exact Walk.From.stop _
  | true =>
    have hs := sharesFile_false priv hf
    unfold Mmap.executeFile
    simp only [hf, Bool.not_true, Bool.false_eq_true, ite_false]
    repeat' hwalk

local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "Mmap.executeFile"; exact Walk.From.of_act (sk_executeFile _ (by assumption))))

set_option maxHeartbeats 4000000 in
theorem sk_mmapExecute (a : Mmap.Arguments) (priv : MmapPriv a) :
    Walk.Act SealKept (Mmap.execute a) := by
  refine Walk.Act.of_from fun _ => ?_
  unfold Mmap.execute
  repeat' hwalk

end ProvableZdr.Gate.Proof.Quiet.Handlers
