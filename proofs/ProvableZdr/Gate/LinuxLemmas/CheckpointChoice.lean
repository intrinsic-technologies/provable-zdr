import LinuxUserProofs.Process.CheckpointChoice
import ProvableZdr.Gate.Contracts.Attempt.Private

/-! # Pairing a checkpoint `mmap` without equal `cap_mmap_addr` floors (lean-x86)

lean-x86 gives `Mmap.validatePlacement` the floor of `cap_mmap_addr`
(`KernelData.capMmapFloor`: 0 with `CAP_SYS_RAWIO`, otherwise the DAC `vm.mmap_min_addr`), and
The proofs package's `MmapRegularSite.selectPair` and `choiceEffects` take
`j.capMmapFloor = s.capMmapFloor` to pair the joint and standalone validations at every address.
The gate does not relate the two kernels' credentials or DAC settings. It does not need to: the
checkpoint mapping is not fixed, so validation sees only an address the kernel placed, at or above
`placementFloor`, and `capMmapFloor ≤ placementFloor` on each side (lemma
`Llama2c.ReadCheckpoint.Mmap.capMmapFloor_le_placementFloor`). There the floor check passes on
both sides whatever the two floors are.

- `capMmapFloor_le_placementFloor`: the engine proof's lemma, restated here;
- `validatePlacement_capFloor`: at a nonfixed candidate address above it, the floor does not decide
  placement;
- `validate_checkpoint_at`: the proofs package's private `validate_checkpoint` at a placed address,
  without the floor equality;
- `selectPairPlaced`, `choiceEffectsPlaced`: the proofs package's `MmapRegularSite.selectPair` and
  `choiceEffects` without `cap`, with the same proofs;
- `waits_of_tmpfs`: a regular tmpfs file's mapping source does not wait (`Source.waits`), so the
  joint and standalone checkpoint forms agree (`selectPair`'s `waits`).
-/

namespace ProvableZdr.Gate.LinuxLemmas
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.EngineProjection

private abbrev vm := LinuxUserProofs.Memory.space

/-- A regular tmpfs file's mapping does not wait on the file: `Source.waits` is false. -/
theorem waits_of_tmpfs {file : FileId} {md : FileMetadata} {description : OpenFile}
    (kind : md.kind = .regular) (tmpfs : md.fileSystemType = some .tmpfs) :
    (Mmap.Source.file file md description).waits = false := by
  simp only [Mmap.Source.waits, kind, tmpfs] <;> decide

/-- The floor `cap_mmap_addr` holds a call to is at or below the one the kernel places at. -/
theorem capMmapFloor_le_placementFloor (s : KernelData) : s.capMmapFloor ≤ s.placementFloor := by
  have dac : s.dacMmapMinAddr.toOption.getD 0 ≤ s.mmapMinAddrAtLeast := by
    unfold KernelData.mmapMinAddrAtLeast KernelData.mmapMinAddr KernelData.dacMmapMinAddr
    split
    · rename_i launch _
      change launch.dacMmapMinAddr ≤ (launch.host.lsmMmapMinAddr.map
        (max launch.dacMmapMinAddr)).getD launch.dacMmapMinAddr
      cases launch.host.lsmMmapMinAddr with
      | none => exact Nat.le_refl _
      | some lsm => exact Nat.le_max_left _ _
    · exact Nat.zero_le _
  unfold KernelData.capMmapFloor KernelData.placementFloor
  split <;> omega

/-- At a candidate address of a nonfixed call, a `cap_mmap_addr` floor at or below the placement
floor does not decide placement. -/
theorem validatePlacement_capFloor {space : AddressSpace} {floor capFloor address : Nat}
    {args : Mmap.Arguments} (keeps : Bool) (picked : args.fixed = false) (below : capFloor ≤ floor)
    (candidate : args.Candidate space floor address) :
    Mmap.validatePlacement space capFloor args address keeps =
      Mmap.validatePlacement space 0 args address keeps := by
  unfold Mmap.validatePlacement
  split
  · rfl
  · rename_i nonzero
    split
    · rfl
    · rename_i fits
      have positive : 0 < Range.byteLength args.length := by
        have : args.length.toNat ≠ 0 := fun zero =>
          nonzero (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq zero))
        unfold Range.byteLength Range.pageCount BackingStore.pageCount BackingStore.pageSize
        omega
      have notFixed : ¬ args.fixed = true := by simp [picked]
      have sized : 0 < Range.byteLength args.length ∧ Range.byteLength args.length ≤ args.addressLimit :=
        ⟨positive, Nat.not_lt.mp fits⟩
      unfold Mmap.Arguments.Candidate at candidate
      rw [if_neg notFixed, if_pos sized] at candidate
      have above : ¬ address < capFloor := Nat.not_lt.mpr (Nat.le_trans below candidate.1)
      simp only [above, Nat.not_lt_zero, ↓reduceIte]

/-- The private mapping checks access and the inode kind on both sides, at an address the joint
kernel placed. -/
theorem validate_checkpoint_at {j s args file} (left : MmapRegularSite j args file)
    (right : MmapRegularSite s args file) {rho} (space : ChildSpace rho (vm j) (vm s) j.backing s.backing)
    (low : j.placementFloor = s.placementFloor) (flags : args.flags = Mmap.Arguments.MAP_PRIVATE)
    (access : left.description.readable?.isNone = right.description.readable?.isNone) {address : Nat}
    (candidate : args.Candidate (vm j) j.placementFloor address) :
    Mmap.validateFile (vm j) j.capMmapFloor args address left.metadata left.description =
    Mmap.validateFile (vm s) s.capMmapFloor args address right.metadata right.description := by
  have privateMap : Mmap.sharesFile args = false := by
    simp only [Mmap.sharesFile,Mmap.Arguments.mappingType,flags]; decide
  have fixed : args.fixed = false := by simp only [Mmap.Arguments.fixed,Mmap.Arguments.hasFlag,flags]; decide
  have solo : args.Candidate (vm s) s.placementFloor address := by
    simpa only [Mmap.Arguments.Candidate,AddressSpace.Unmapped,space.regions,low] using candidate
  have place (a b : Bool) :
      Mmap.validatePlacement (vm j) j.capMmapFloor args address a =
      Mmap.validatePlacement (vm s) s.capMmapFloor args address b := by
    rw [validatePlacement_capFloor a fixed (capMmapFloor_le_placementFloor j) candidate,
      validatePlacement_capFloor b fixed (capMmapFloor_le_placementFloor s) solo,
      space.mmap_placement 0 args address a]
    simp only [Mmap.validatePlacement,Mmap.Arguments.fixedAddressError?,fixed,Bool.false_eq_true,↓reduceIte,
      Option.filter_none]
  have unreadable (f : OpenFile) (usable : f.hasFlag Files.OpenFlags.O_PATH = false) :
      f.readable?.isNone = (f.status.toNat % 4 != 0 && f.status.toNat % 4 != 2) := by
    by_cases a : f.status.toNat % 4 = 0 <;> by_cases b : f.status.toNat % 4 = 2 <;>
      simp [OpenFile.readable?, OpenFile.Readable, usable, a, b]
  rw [unreadable _ left.usable, unreadable _ right.usable] at access
  simp only [Mmap.validateFile,left.kind,right.kind,Mmap.maxMappedSize,
    privateMap,Bool.false_and,Bool.false_eq_true,↓reduceIte,access]
  rw [place _ (right.metadata.fileSystemType.any (·.properties.keepsFixedAddress))]

/-- `MmapRegularSite.selectPair` without equal `cap_mmap_addr` floors. -/
theorem selectPairPlaced {j s args file} (left : MmapRegularSite j args file)
    (right : MmapRegularSite s args file) {rho} (space : ChildSpace rho (vm j) (vm s) j.backing s.backing)
    (low : j.placementFloor = s.placementFloor)
    (flags : args.flags = Mmap.Arguments.MAP_PRIVATE)
    (access : left.description.readable?.isNone = right.description.readable?.isNone)
    (waits : left.source.waits = right.source.waits)
    (choice : Mmap.Choice (vm j) j.placementFloor args left.form) :
    let a := Mmap.selectFile j left.task.space (vm j) args (.file file left.metadata left.description) choice
    let b := Mmap.selectFile s right.task.space (vm s) args (.file file right.metadata right.description)
      (left.matchingChoice right space low flags waits choice)
    (∃ err : Errno, a = .error (.returning err.result j) ∧ b = .error (.returning err.result s)) ∨
    (∃ addr, a = .ok (file,addr,Mmap.sharedMayWrite left.metadata left.description) ∧
      b = .ok (file,addr,Mmap.sharedMayWrite right.metadata right.description)) := by
  have fixed : args.replaces = false := by simp only [Mmap.Arguments.replaces,Mmap.Arguments.hasFlag,flags]; decide
  have forms := (privconst% LinuxUserProofs.Process.CheckpointChoice LinuxUserProofs.EngineProjection.form_agrees)
    left right flags waits
  have castForm := privconst% LinuxUserProofs.Process.CheckpointChoice LinuxUserProofs.EngineProjection.resolve_castForm
  cases choice with
  | allocated addr =>
    have checks := validate_checkpoint_at left right space low flags access addr.property
    cases check : Mmap.validateFile (vm s) s.capMmapFloor args addr.val right.metadata right.description with
    | none =>
      exact .inr ⟨addr.val,by simp only [Mmap.selectFile,Mmap.Choice.resolve,checks,check],
        by
          simp only [Mmap.selectFile, MmapRegularSite.matchingChoice]
          rw [castForm forms]
          simp only [ChildSpace.mmapChoice, Mmap.Choice.resolve, check]⟩
    | some err =>
      exact .inl ⟨err,by simp only [Mmap.selectFile,Mmap.Choice.resolve,checks,check],
        by
          simp only [Mmap.selectFile, MmapRegularSite.matchingChoice]
          rw [castForm forms]
          simp only [ChildSpace.mmapChoice, Mmap.Choice.resolve, check]⟩
  | failed err allowed =>
    exact .inl ⟨err,by simp only [Mmap.selectFile,Mmap.Choice.resolve,fixed,Bool.false_and,Bool.false_eq_true,↓reduceIte],
      by
        simp only [Mmap.selectFile, MmapRegularSite.matchingChoice]
        rw [castForm forms]
        simp only [ChildSpace.mmapChoice, Mmap.Choice.resolve, fixed, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]⟩
  | failedAfterUnmap _ replaces _ => simp only [fixed,Bool.false_eq_true] at replaces

/-- `MmapRegularSite.choiceEffects` without equal `cap_mmap_addr` floors. -/
theorem choiceEffectsPlaced {j s args file} {post : KernelData → KernelData → Prop}
    (left : MmapRegularSite j args file)
    (right : MmapRegularSite s args file) {rho} (space : ChildSpace rho (vm j) (vm s) j.backing s.backing)
    (low : j.placementFloor = s.placementFloor)
    (flags : args.flags = Mmap.Arguments.MAP_PRIVATE)
    (access : left.description.readable?.isNone = right.description.readable?.isNone)
    (waits : left.source.waits = right.source.waits)
    (before : post j s)
    (choice : Mmap.Choice (vm j) j.placementFloor args left.form)
    (installed : ∀ addr writable, Mmap.selectFile j left.task.space (vm j) args
      (.file file left.metadata left.description) choice = .ok (file,addr,writable) → post
        (Mmap.mapFilePages j left.task.space args file addr false ⟨0,Nat.zero_le _⟩)
        (Mmap.mapFilePages s right.task.space args file addr false ⟨0,Nat.zero_le _⟩)) :
    ∃ a b : Effect, EffectOrGap (left.choiceEffect choice) a ∧
      EffectOrGap (right.choiceEffect (left.matchingChoice right space low flags waits choice)) b ∧
      a.value = b.value ∧ post a.kernel b.kernel := by
  have install := privconst% LinuxUserProofs.Process.CheckpointChoice LinuxUserProofs.EngineProjection.install_private
  rcases selectPairPlaced left right space low flags access waits choice with ⟨err,l,r⟩ | ⟨addr,l,r⟩
  · exact ⟨.returning err.result j,.returning err.result s,.inl (by simp only [MmapRegularSite.choiceEffect,l]),
      .inl (by simp only [MmapRegularSite.choiceEffect,r]),rfl,before⟩
  · have selected {k : KernelData} (site : MmapRegularSite k args file) (ch)
        (hw : Mmap.selectFile k site.task.space (vm k) args (.file file site.metadata site.description) ch =
          .ok (file,addr,Mmap.sharedMayWrite site.metadata site.description)) :
        EffectOrGap (site.choiceEffect ch)
          (.returning (BitVec.ofNat 64 addr) (Mmap.mapFilePages k site.task.space args file addr false ⟨0,Nat.zero_le _⟩)) := by
      cases gap : Mmap.chargeGap? k file with
      | some reason => exact .inr ⟨reason,by simp only [MmapRegularSite.choiceEffect,hw,gap]⟩
      | none => exact .inl (by simp only [MmapRegularSite.choiceEffect,hw,gap,install flags])
    exact ⟨_,_,selected left choice l,selected right _ r,by simp only [Effect.returning],
      by simpa only [Effect.returning] using installed addr _ l⟩

end ProvableZdr.Gate.LinuxLemmas
