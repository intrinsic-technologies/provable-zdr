import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFseekSentinels.Window
import ProvableZdr.Llama2c.Calls.HeapFields

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Img Musl.Stdio Basic Llama2c.Calls Llama2c.ReadCheckpoint
open Llama2c.ReadCheckpoint.CheckpointClosure Llama2c.ReadCheckpoint.CheckpointReadObligations
open Mallocng

/-- `fseek` keeps `ReaderSentinels`.

    Proof: as for `afterFopenSentinels`, for `fseek`. -/
theorem afterFseekSentinels {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.afterFseekSentinelsType l := by
  intro ds0 H0 fp H a v ds ds' x y t outer o rs frame sent pre file args regs entry post pre' ex atY noEntry store physical kernel
  obtain ⟨nom, raw, elapsed, _⟩ := post
  have rsp : a.caller.rsp = readerSp l ds0 - 96 := by
    change word a.caller.args 4 = _
    rw [args, regs.rsp]
  have surv := (TimerReader.fseekSurvives pre.2 raw.1).congr elapsed.memory.1 elapsed.memory.2.1
  change word a.caller.args 7 = fp at file
  rw [← pre.1.2, store, rsp, file] at surv
  obtain ⟨_, _, _, heap, _, _, _, _, stdio, _⟩ := frame.files
  have inv : HeapInv (heapEnv l) x.machine.external H := frame.at_ ▸ heap.inv
  have owned := (stdio.heapFiles ⟨fp, .checkpoint⟩ List.mem_cons_self).2.1
  obtain ⟨above, w, ha⟩ := frame.statics.window
  apply AfterFseekSentinels.carry sent
  intro d lo hi
  dsimp only
  apply surv.load (Frame.Mapped.of_readable (w.readAt (by omega) (by omega)))
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact w.apartAt (k' := 32) (by omega) (by decide) (by omega) (by omega) (by omega)
  obtain rfl := List.mem_singleton.mp hr
  let sp := readerSp l ds0
  have base : sp - 96 - BitVec.ofNat 64 d =
      sp + 24 + 968 - BitVec.ofNat 64 (1088 + d) := by
    simp [BitVec.ofNat_add]; bv_omega
  have win : Window (atPrefix l ds0).external (sp + 24 + 968) 32712 56 := frame.cut0.extra.locals.heap.window
  obtain ⟨r, member, lower, upper⟩ := frame.cut0.extra.locals.layout.stackForeign
  have foreign : FileHeap.Foreign (heapEnv l) (sp - 96 - BitVec.ofNat 64 d) 1 := by
    refine ⟨r, member, ?_, ?_⟩
    · change r.1.toNat ≤ (sp + 24 + 968 - BitVec.ofNat 64 32712).toNat at lower
      rw [base, win.at_ (k := 1088+d) (by omega)]
      rw [win.base] at lower
      omega
    · change (sp + 24 + 968 - BitVec.ofNat 64 32712).toNat + (32712 + 56) ≤ _ at upper
      rw [base, win.at_ (k := 1088+d) (by omega)]
      rw [win.base] at upper
      omega
  have apart := (alloc_foreign inv owned foreign).symm
  apply w.injective.apart (w.readAt (k := d) (n := 1) (by omega) (by omega)).1
  · exact ((stdio.heapFiles ⟨fp, .checkpoint⟩ List.mem_cons_self).2.2.1.readable).1
  · have withinFile : Within (fp, Musl.Stdio.fileBytes) (fp, allocationBytes) :=
      ⟨Nat.le_refl _, Nat.add_le_add_left (by decide : Musl.Stdio.fileBytes ≤ allocationBytes) _⟩
    exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ withinFile apart

end ProvableZdr.Llama2c.Parts.Checkpoint
