import ProvableZdr.Gate.Proof.Sub.KfProvenance.ScalarCopy
import ProvableZdr.Gate.Contracts.Wire.ReadbackPages
import ProvableZdr.Gate.Proof.PageSeparation
import ProvableZdr.Gate.Contracts.Cleanup.ScrubStep
import ProvableZdr.Gate.Contracts.Sink.Readback

namespace ProvableZdr.Gate.Proof.Sub.KfProvenance
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- A scalar scatter can copy more bytes than the read reports. Its first
byte still agrees with the observed byte in the parent's return buffer. -/
theorem marker_of_scatter {e : Edge} {c : Call} {q : LinuxUser.Pipe} {byte : UInt8}
    {ctx sc : Context} {len copied : Nat} {task after : Task}
    (parent : c.tid = pid1) (result : c.result = some 1)
    (recorded : returnedBytes e c c.args.arg2 = some (octets [byte]))
    (positive : 0 < copied)
    (scatter : (Contracts.Sink.scatterRead [⟨c.args.arg2.toNat,len⟩] (q.peek len)).run ctx = .ok (copied,sc))
    (current : ctx.kernel.currentTask? = some task)
    (found : e.after.external.task? pid1 = some after) (sameSpace : after.space = task.space)
    (zero : task.space = ⟨0⟩) (pages : Control.PrivateBacking e.after)
    (spaces : e.after.external.spaces = sc.kernel.spaces)
    (backing : e.after.external.backing = sc.kernel.backing) :
    q.peek 1 = [byte] := by
  have fits : (q.peek len).length ≤ len := by simp [LinuxUser.Pipe.peek, Nat.min_le_left]
  obtain ⟨bound, range, copy⟩ := HandlerWalks.positive_scalar_copy fits positive scatter
  obtain ⟨_, who, sp, was, atSpace, store⟩ := Contracts.Attempt.copyToUser_frame copy
  cases Option.some.inj (current.symm.trans was)
  have mapped : e.after.external.space? after.space = some sp := by
    simpa only [KernelData.space?, sameSpace, spaces] using atSpace
  have physical := pages sp (by simpa only [sameSpace, zero] using mapped)
  rw [← backing] at store
  obtain ⟨owner, ownerAt, readable⟩ := Contracts.Wire.copyToUser_readable copy
  cases Option.some.inj (current.symm.trans ownerAt)
  have recordedMem : memory e.after pid1 c.args.arg2.toNat 1 = some (octets [byte]) := by
    simpa [returnedBytes, result, parent, guard] using recorded
  have byteRead := ((privconst% ProvableZdr.Gate.Contracts.Cleanup.ScrubStep
    ProvableZdr.Gate.Proof.Cleanup.memory_one) found mapped).mp recordedMem
  have used : 1 ≤ ((q.peek len).take copied).length := by rw [List.length_take]; omega
  have mem := Contracts.Sink.memory_after_copy found mapped store (n := 1) (by
    intro i hi
    obtain ⟨sp', row, access⟩ := readable i hi
    cases Option.some.inj (atSpace.symm.trans row)
    obtain ⟨m, lookup, allows⟩ := (Option.any_eq_true _ _).mp access
    obtain ⟨page, bp⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp allows).2
    have loc : LinuxUserProofs.Memory.location sp (c.args.arg2.toNat + i) =
        some (page, (c.args.arg2.toNat + i) % BackingStore.pageSize) := by
      simp [LinuxUserProofs.Memory.location, AddressSpace.resolve, AddressSpace.mappingAt?, lookup, bp]
    exact ⟨_, _, loc, (VM.writeBytes_nextPage store) ▸ physical.allocated _ _ (VM.location_backing_page loc)⟩)
    (by
      intro i hi j hj ne cell left right
      exact ne (Nat.add_left_cancel (physical.separate _ _ cell left right)))
    used (by omega) (by
      intro i hi
      obtain rfl : i = 0 := by omega
      rw [Nat.add_zero, byteRead.2]; rfl)
  have eq := congrArg (fun b : ByteArray => b.data.toList) (Option.some.inj (mem.symm.trans recordedMem))
  simpa [octets, LinuxUser.Pipe.peek, List.take_take, Nat.min_eq_left (show 1 ≤ min copied len by omega)] using eq

end ProvableZdr.Gate.Proof.Sub.KfProvenance
