import ProvableZdr.Mallocng.MappingSites
import ProvableZdr.Mallocng.AllocMeta.MmapCall

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86Proofs LinuxUser LinuxUserProofs
open LinuxUser.Syscalls.Memory

/-- The exact raw arguments at both group and individually mapped allocation sites. -/
abbrev groupMmapArgs (len : BitVec 64) : Mmap.Arguments := ⟨0,len,3,0x22,-1,0⟩

/-- For every kernel placement reply, either the old kernel returns an error
or the current space gains precisely the chosen anonymous RW mapping. The
address range lies within task size and was entirely unmapped at entry. -/
theorem groupMmap_effect (m : KernelData) (id : AddressSpaceId) (sp : AddressSpace)
    (len : BitVec 64) (choice : Mmap.Choice sp m.placementFloor (groupMmapArgs len) (.ofAnonymous (groupMmapArgs len))) :
    let e := Mmap.effect m id sp (groupMmapArgs len) choice
    (e.kernel=m ∧ LinuxUserProofs.Musl.ErrorResult e.value) ∨
    ∃ addr, e.value=BitVec.ofNat 64 addr ∧ addr % 4096=0 ∧ BackingStore.pageSize≤addr ∧
      0<Range.byteLength len ∧ addr+Range.byteLength len≤Range.taskSize ∧
      sp.Unmapped (addr/4096) (Range.pageCount len) ∧
      e.kernel=m.mapFreshPages id (addr/4096) (Range.pageCount len) ⟨true,true,false⟩ := by
  have rep : (groupMmapArgs len).replaces=false := by
    simp [Mmap.Arguments.replaces,Mmap.Arguments.hasFlag,Mmap.Arguments.MAP_FIXED,Mmap.Arguments.MAP_FIXED_NOREPLACE]
  have fix : (groupMmapArgs len).fixed=false := by
    simp [Mmap.Arguments.fixed,Mmap.Arguments.hasFlag,Mmap.Arguments.MAP_FIXED,Mmap.Arguments.MAP_FIXED_NOREPLACE]
  have lim : (groupMmapArgs len).addressLimit=Range.taskSize := by
    simp [Mmap.Arguments.addressLimit,Mmap.Arguments.hasFlag,Mmap.Arguments.MAP_32BIT]
  dsimp only
  unfold Mmap.effect
  simp only [show ((0:BitVec 64).toNat % BackingStore.pageSize != 0)=false from rfl,Bool.false_eq_true,↓reduceIte]
  cases choice with
  | failed err =>
    left
    simp only [Mmap.Choice.resolve,rep,Bool.false_and,Bool.false_eq_true,↓reduceIte,Syscalls.Effect.returning]
    exact ⟨by first | rfl | trivial,(ProvableZdr.Llama2c.Basic.Space.errno_of_result err).1⟩
  | failedAfterUnmap err h => rw [rep] at h; cases h
  | allocated pick =>
    obtain ⟨addr,cand⟩ := pick
    simp only [Mmap.Choice.resolve]
    cases valid : Mmap.validate sp m.capMmapFloor (groupMmapArgs len) addr with
    | some err =>
      left
      simp only [Syscalls.Effect.returning]
      exact ⟨by first | rfl | trivial,(ProvableZdr.Llama2c.Basic.Space.errno_of_result err).1⟩
    | none =>
      have placed : Mmap.validatePlacement sp m.capMmapFloor (groupMmapArgs len) addr=none := by
        unfold Mmap.validate at valid
        split at valid
        · cases valid
        · assumption
      unfold Mmap.validatePlacement at placed
      split at placed
      · cases placed
      rename_i nz
      split at placed
      · cases placed
      rename_i below
      have pos : 0<Range.byteLength len := by
        unfold Range.byteLength Range.pageCount BackingStore.pageCount
        simp only [beq_iff_eq] at nz
        have ne : len.toNat≠0 := fun h => nz (BitVec.eq_of_toNat_eq h)
        unfold BackingStore.pageSize; omega
      have bound : Range.byteLength len≤Range.taskSize := by
        simpa only [lim,Nat.not_lt] using below
      unfold Mmap.Arguments.Candidate at cand
      simp only [fix,Bool.false_eq_true,↓reduceIte,lim,show 0<Range.byteLength (groupMmapArgs len).length from pos,
        show Range.byteLength (groupMmapArgs len).length≤Range.taskSize from bound,and_self] at cand
      have floor : BackingStore.pageSize≤addr := Nat.le_trans (Nat.le_max_left _ _) cand.1
      right
      refine ⟨addr,rfl,cand.2.1,floor,pos,cand.2.2.1,cand.2.2.2,?_⟩
      have rwPerm : protectionPermissions 3=⟨true,true,false⟩ := by decide
      simp only [Mmap.install,Syscalls.Effect.returning,Mmap.Arguments.permissions,Mmap.Arguments.hasFlag,
        Mmap.Arguments.mappingType,Mmap.Arguments.MAP_TYPE,Mmap.Arguments.MAP_SHARED,Mmap.Arguments.MAP_GROWSDOWN,
        BitVec.reduceAnd,BitVec.reduceBEq,Bool.false_eq_true,ite_false,rwPerm,show (0#64 != 0) = false by decide,show BackingStore.pageSize = 4096 from rfl]

end ProvableZdr.Mallocng.AllocSlot
