import ProvableZdr.Llama2c.ReadCheckpoint.ReopenAccess

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio

/-- The resources selected by the checkpoint task before entering musl's raw open. -/
abbrev reopenResources {k ptr} (room : OpenEntry.KernelRoom k ptr false) : Open.Resources :=
  ⟨room.space,room.table,room.ctx,room.task.credentials,room.task.fileTable,room.limit,k.descriptorCeilingNat⟩

/-- Admit the raw O_RDONLY wrapper with the original pathname at every permitted
backing. Lookup finds the release inode, ruling out file creation. -/
theorem rawOpenPre {initial tid body ckpt tok} (files : Spec.Llama2c.FilesAre initial tid body ckpt tok)
    (c : Call) (room : OpenEntry.KernelRoom c.mem (word c.args 7) false)
    (fs : c.mem.fileSystem = initial.external.fileSystem) (flags : word c.args 6 = 0)
    (wide : RegsWide [3] c.args) (entry : Musl.WrapperEntry image.code c.args c.mem Musl.openDepth)
    (apart : Apart c.mem (word c.args 7) 8 (Musl.wrapperFrame c.args Musl.openDepth).1
      (Musl.wrapperFrame c.args Musl.openDepth).2) :
    (Musl.openSpec image.code).pre (c.args,c.mem) c.args c.mem := by
  refine ⟨rfl,rfl,wide,entry,?_⟩
  intro k kept
  have load := kept.2 (word c.args 7) (Nat.le_trans room.path.low (by decide : AddressSpace.userAddressLimit ≤ Memory.userLimit))
    (fun w hw => List.mem_singleton.mp hw ▸ apart)
  have selected : Memory.space c.mem = room.space := by simp [Memory.space,room.selected]
  have bytes := (PathBytes.ofWord room.path).ofLoad selected (kept.space.trans selected) load
  obtain ⟨backing,rfl⟩ := kept.1
  let a := Musl.openArguments c.args
  have ro : a.arg2 = Spec.Llama2c.openFlagsRO := by
    change BitVec.signExtend 64 ((word c.args 6).setWidth 32 ||| OpenFlags.O_LARGEFILE) = _
    rw [flags]; decide
  have decoded : (Open.Arguments.decode a).toRequest = OpenLookup.readOnlyRequest a.arg1 a.arg3 := by
    simp only [Open.Arguments.decode,Open.Arguments.toRequest,ro,OpenLookup.readOnlyRequest]
  obtain ⟨f⟩ := bytes.facts files {c.mem with backing := backing} fs room.mapped (reopenResources room) _ a.arg3 false
  refine ⟨room.task,room.proc,room.limit,room.space,room.table,room.ctx,room.current,room.process,
    room.descriptorLimit,room.selected,room.descriptors,room.cwd,?_,?_,?_,?_⟩
  · intro reservation
    obtain ⟨free, _⟩ := room.available _ room.descriptors
    apply Classical.byContradiction
    intro high
    change ¬ reservation.descriptor < 2147483648 at high
    change room.table.descriptors.get? 3 = none at free
    have gt : 3 < reservation.descriptor := Nat.lt_of_lt_of_le (by decide : 3 < 2147483648) (Nat.le_of_not_gt high)
    have low := reservation.lowest
    simp only [FileTable.LowestFree,FileTable.lowestFree,Bool.and_eq_true,Nat.zero_le,decide_true,
      Bool.true_and,List.all_eq_true,List.mem_range,Bool.or_eq_true,Nat.not_lt_zero,decide_false,
      Bool.false_eq_true,false_or] at low
    have occupied := low.2 3 gt
    rw [free] at occupied
    contradiction
  · change Musl.OpenPathAccess _ room.space (Open.Arguments.decode a).toRequest
    rw [decoded]
    exact bytes.openAccess room.selected room.path.word a.arg3
  · intro p hp parent name md created
    change Open.prepare _ _ (Open.Arguments.decode a).toRequest = _ at hp
    rw [decoded] at hp created
    cases f.prepared.symm.trans hp
    cases f.lookup.symm.trans created
  · change Musl.OpenNoGap _ _ (Open.Arguments.decode a).toRequest ∧
      OpenTruncateTargets _ _ _ _ ∧ Musl.OpenNoKvm _ _ _
    rw [decoded]
    -- The read-only open modifies nothing, so it reaches no ELF-interpreter gap.
    refine ⟨⟨?_,?_,?_,OpenTruncateTargets.of_no_truncate f.noTruncate,
      OpenInterpreterNoGap.of_readOnly (by
        change (OpenLookup.readOnlyRequest 0).modifies = false; decide +kernel)⟩,
      OpenTruncateTargets.of_no_truncate f.noTruncate,?_⟩
    · intro reason bad; cases f.prepared.symm.trans bad
    · intro p hp reason bad; cases f.prepared.symm.trans hp
      cases f.lookup.symm.trans bad
    · intro p hp file md found reason bad; cases f.prepared.symm.trans hp
      cases f.lookup.symm.trans found; cases f.opened.symm.trans bad
    · intro p hp file md found target k' opened object
      cases f.prepared.symm.trans hp; cases f.lookup.symm.trans found
      cases f.opened.symm.trans opened; intro eq; cases eq

end ProvableZdr.Llama2c.ReadCheckpoint
