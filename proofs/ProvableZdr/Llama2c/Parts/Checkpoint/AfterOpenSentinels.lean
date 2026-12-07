import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFseekSentinels.Window
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReopened

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Img Musl.Stdio Basic Llama2c.Calls Llama2c.ReadCheckpoint
open Llama2c.ReadCheckpoint.CheckpointClosure Llama2c.ReadCheckpoint.CheckpointReadObligations
open Mallocng

/-- The raw `open` keeps `ReaderSentinels`.

    Proof: as for `afterFopenSentinels`, for the `open` wrapper. -/
theorem afterOpenSentinels {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.afterOpenSentinelsType l := by
  intro ds0 H0 c v ds ds' x y t outer o rs frame sent pre flags path regs extra entry post opened pre' ex atY noEntry store physical kernel
  obtain ⟨nom, raw, elapsed, _⟩ := post
  obtain ⟨args, mem⟩ := c
  obtain rfl : v = args := pre.1
  obtain rfl : x.machine.external = mem := pre.2.1
  let call : Call := ⟨v, x.machine.external⟩
  obtain ⟨_, _, _, _, _, table, sel, free⟩ := frame.files
  obtain ⟨proc, limit, process, bound⟩ := frame.kernel.nofileLimit
  obtain ⟨ctx, cwd⟩ := frame.kernel.fsContext
  obtain ⟨space, selected, _⟩ := frame.kernel.space
  obtain ⟨task, _, staged, _⟩ := frame.kernel.staged
  have cur := entry.running.current
  have active : x.machine.external.currentTask? = some task := by
    simp [KernelData.currentTask?, cur, staged.found]
  have available : OpenLookup.Available x.machine.external 3 := by
    intro tab htab
    obtain rfl := Option.some.inj (htab.symm.trans sel)
    refine ⟨free 3 (by decide), ?_⟩
    · have present {i f} (hf : LinuxUserPrelude.descriptorFile? x.machine l.tid i = some f) :
          (tab.descriptors.get? i).isSome = true := by
        have hft : x.machine.external.fileTable? task.fileTable = some tab := by
          simpa [KernelData.currentFileTable?, active] using sel
        cases h : tab.descriptors.get? i with
        | none =>
          change tab.descriptors[i]? = none at h
          simp [LinuxUserPrelude.descriptorFile?, staged.found, hft, h] at hf
        | some _ => rfl
      intro i hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact present frame.physical.2.stdin
      · exact present frame.physical.2.stdout
      · exact present frame.physical.2.stderr
  have bytes := extra.pathBytes
  have wordPath : OpenLookup.PathWord space x.machine.external.backing (word v 7) false := by
    rw [path, ← show Memory.space x.machine.external = space by simp [Memory.space, selected]]
    exact ⟨bytes.low, bytes.slash, bytes.name, bytes.nul,
      accessiblePrefix_of_accessible _ _ _ .Memory_Read (.inl rfl) extra.pathRead.2
        extra.pathRead.1 frame.kernel.allocatedMappings⟩
  let room : OpenEntry.KernelRoom call.mem (word call.args 7) false :=
    ⟨task, proc, limit, space, table, ctx, active, process, bound, selected, sel, cwd,
      frame.kernel.idsMapped, frame.kernel.noKvm, wordPath, available⟩
  obtain ⟨above, w, ha⟩ := frame.statics.window
  have slot : Musl.wrapperFrame v Musl.openDepth = (readerSp l ds0 - 96 - 128, 128) := by
    unfold Musl.wrapperFrame Musl.openDepth
    change (word v 4 - _, _) = _
    rw [regs.rsp]; rfl
  have pathApart : Apart x.machine.external (word v 7) 8 (Musl.wrapperFrame v Musl.openDepth).1
      (Musl.wrapperFrame v Musl.openDepth).2 := by
    rw [slot, path]
    apply w.injective.apart extra.pathRead.1 (w.readAt (k := 128) (n := 128) (by decide) (by omega)).1
    right
    dsimp only
    rw [w.at_ (k := 128) (by decide)]
    have floor := frame.statics.floor
    have sub : (readerSp l ds0 - 96).toNat = (readerSp l ds0).toNat - 96 :=
      rsp_sub_toNat (k := 96) (by omega)
    rw [sub]
    have h := frame.cut0.extra.modelPath.2.2.2.2.1
    change (readerSp l ds0 + 24 + 968).toNat ≤ _ at h
    have top := frame.statics.top
    change (readerSp l ds0).toNat ≤ 2^47 - 4096 at top
    simp only [BitVec.toNat_add, show (24 : BitVec 64).toNat = 24 from rfl,
      show (968 : BitVec 64).toNat = 968 from rfl] at h
    omega
  have reopened := (TimerReader.checkpointReopened l (c := call) pre raw room
    frame.kernel.fileSystem flags pathApart).1
  have errno : Musl.errnoSlotOf v x.machine.external = 0x4180ac := by
    change memLoad x.machine.external (word v 53) 64 + 0x34 = _
    rw [regs.fs, frame.statics.tls.2]; decide
  apply AfterFseekSentinels.carry sent
  intro d lo hi
  dsimp only
  rw [← store, Musl.memLoad_of_memory elapsed.memory.1 elapsed.memory.2.1]
  let p := readerSp l ds0 - 96 - BitVec.ofNat 64 d
  have same := reopened.wordAt p (w.readAt (k := d) (n := 8) (by omega) (by omega)).1
    (by rw [show call.args = v from rfl, slot]; exact w.apartAt (k' := 128) (by omega) (by decide) (by omega) (by omega) (by omega))
    (by change Apart _ p 8 (Musl.errnoSlotOf v x.machine.external) 4; rw [errno]; exact AfterFseekSentinels.errnoApart frame hi (by decide))
  have byte := memByte_of_memLoad_eq same 0 (by decide)
  simpa [memLoad, p, call] using congrArg UInt8.toBitVec byte

end ProvableZdr.Llama2c.Parts.Checkpoint
