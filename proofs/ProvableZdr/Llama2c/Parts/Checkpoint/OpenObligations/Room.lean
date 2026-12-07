import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations

namespace ProvableZdr.Llama2c.Parts.Checkpoint.OpenObligations
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Img Musl.Stdio Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointReadObligations

theorem room {l ds0 H0 ds s} {p : BitVec 64}
    (frame : ReaderFrame l ds0 H0 .closed ds s) (extra : ReaderExtra l ds0 s.external)
    (current : s.external.current = some l.tid) (path : p = reg (atPrefix l ds0) .rdi) :
    Nonempty (OpenEntry.KernelRoom s.external p false) := by
  subst p
  obtain ⟨_, _, _, _, _, t, also, free⟩ := frame.files
  have kernel := frame.kernel
  have pipe := frame.physical.2
  obtain ⟨proc, lim, process, bound⟩ := kernel.nofileLimit
  obtain ⟨ctx, cwd⟩ := kernel.fsContext
  obtain ⟨space, selected, _⟩ := kernel.space
  obtain ⟨task, _, staged, _⟩ := kernel.staged
  have active : s.external.currentTask? = some task := by
    simp [KernelData.currentTask?, current, staged.found]
  have view : Memory.space s.external = space := by simp [Memory.space, selected]
  obtain ⟨low, slash, name, nul⟩ := extra.pathBytes
  refine ⟨⟨task, proc, lim, space, t, ctx, active, process, bound, selected, also, cwd,
    kernel.idsMapped, kernel.noKvm, view ▸ ⟨low, slash, name, nul,
      accessiblePrefix_of_accessible _ _ _ .Memory_Read (.inl rfl) extra.pathRead.2
        extra.pathRead.1 kernel.allocatedMappings⟩, ?_⟩⟩
  intro table selected
  obtain rfl := Option.some.inj (also.symm.trans selected)
  refine ⟨free 3 (by decide), ?_⟩
  · have present {i file} (found : descriptorFile? s l.tid i = some file) :
        (t.descriptors.get? i).isSome = true := by
      cases task : s.external.task? l.tid with
      | none => simp [descriptorFile?, task] at found
      | some task_ =>
        have selected' : s.external.fileTable? task_.fileTable = some t := by
          simpa [KernelData.currentFileTable?, KernelData.currentTask?, current, task] using also
        cases entry : t.descriptors.get? i with
        | none =>
          change t.descriptors[i]? = none at entry
          simp [descriptorFile?, task, selected', entry] at found
        | some _ => rfl
    intro i hi
    change i < 3 at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact present pipe.stdin
    · exact present pipe.stdout
    · exact present pipe.stderr

theorem pathApart {l ds0 H0 ds s v}
    (frame : ReaderFrame l ds0 H0 .closed ds s) (regs : ReaderCallEntry l ds0 v)
    (path : word v 7 = reg (atPrefix l ds0) .rdi) :
    Apart s.external (word v 7) 8 (Musl.wrapperFrame v Musl.openDepth).1 Musl.openDepth := by
  obtain ⟨above, win, _⟩ := frame.statics.window
  have low := frame.statics.floor
  have top := frame.statics.top
  have bound := frame.cut0.extra.modelPath.2.2.2.2.2.1
  have high := frame.cut0.extra.modelPath.2.2.2.2.1
  change (readerSp l ds0 + 24 + 968).toNat ≤ _ at high
  change (readerSp l ds0).toNat ≤ 2^47 - 4096 at top
  have sp : (224 : BitVec 64) ≤ readerSp l ds0 := BitVec.le_def.mpr (by change 224 ≤ _; omega)
  have wf : (Musl.wrapperFrame v Musl.openDepth).1 = readerSp l ds0 - 224 := by
    change word v 4 - 128 = _
    rw [regs.rsp]; bv_omega
  rw [wf, path]
  apply win.injective.apart (Nat.le_trans bound (by decide : AddressSpace.userAddressLimit ≤ Memory.userLimit))
  · change (readerSp l ds0 - 224).toNat + 128 ≤ 2^47
    rw [BitVec.toNat_sub_of_le sp]
    change _ - 224 + 128 ≤ _; omega
  · right
    change (readerSp l ds0 - 224).toNat + 128 ≤ (reg (atPrefix l ds0) .rdi).toNat
    rw [BitVec.toNat_sub_of_le sp]
    simp only [BitVec.toNat_add] at high
    change ((_ + 24) % 2^64 + 968) % 2^64 ≤ (reg (atPrefix l ds0) .rdi).toNat at high
    change (readerSp l ds0).toNat - 224 + 128 ≤ (reg (atPrefix l ds0) .rdi).toNat
    omega

end ProvableZdr.Llama2c.Parts.Checkpoint.OpenObligations
