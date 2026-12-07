import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
import ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.FcloseReplies
import ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.FcloseInterior

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Img ProvableZdr.Mallocng ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.Musl.Stdio.Interior
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
open ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.Closures
open ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.FcloseReplies
open ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.FcloseInterior

/-- The reader chain supplies the entry frame and call witnesses. -/
theorem checkpointFcloseObligations {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.checkpointFcloseObligationsType l := by
  intro ds0 H0 fp H a v ds x t outer frame pre context hE regs _noLock entry
  have ⟨⟨argsEq, preEq⟩, _, readyA⟩ := pre
  have hspV : word v 4 = reg x.machine .rsp := by
    have hent := entry.enter
    rw [Thread.enterFn_of_func Fclose.lookup] at hent
    cases hent
    have rel := running_relation entry.agrees entry.running
    exact congrArg (Value.get 64) (rel.boundary.at_knows 4 4
      (by change (4, 4) ∈ entryMap (Fn.fclose.live 0); decide +kernel)).2
  have hspSub : (reg x.machine .rsp).toNat = (readerSp l ds0).toNat - 96 := by
    rw [← hspV, regs.rsp]
    have hge : (96 : BitVec 64) ≤ readerSp l ds0 :=
      BitVec.le_def.mpr (by have := frame.statics.floor; change 96 ≤ _; omega)
    rw [BitVec.toNat_sub_of_le hge]; rfl
  have hfloor : 0x401000 + fcloseClosure.names.maxDepth + 8 ≤ (reg x.machine .rsp).toNat := by
    have hmd : fcloseClosure.names.maxDepth = 248 := rfl
    have := frame.statics.floor
    omega
  have hfloorFree : 0x401100 + 32 ≤ (reg x.machine .rsp).toNat := by
    have := frame.statics.floor; omega
  have htopFree : (reg x.machine .rsp).toNat ≤ AddressSpace.userAddressLimit := by
    have := frame.statics.top; omega
  obtain ⟨_, _, hstaged, _, _⟩ := entry.kernel.staged
  have w : Walked fcloseClosure l ds x outer :=
    fcloseWalked_sub pre entry.kernel.quiet.current entry.kernel.noKvm entry.enter
      entry.agrees entry.running entry.only hfloor entry.kernel.socketAbsent hstaged.zombies
  have ranked : GenericRankedReturnLogged l ds x outer (fcloseTraceSpec l.tid) a :=
    fcloseTraceRankedReturn_sub pre entry.kernel.quiet.current entry.kernel.noKvm entry.enter
      entry.agrees entry.running entry.only hfloor entry.kernel.socketAbsent hstaged.zombies
  obtain ⟨_, _, _, heapAtH, _⟩ := frame.files
  have inv0 : HeapInv (heapEnv l) x.machine.external a.H := by
    rw [context.heap, ← frame.at_]; exact heapAtH.inv
  refine {
    stepInv := fun inside log _ phys kf retOk go => by
      obtain ⟨_, rankTrace⟩ := scopedRank_of_interior w (fcloseTraceContract l.tid) pre entry.enter
        entry.agrees entry.running entry.only ranked (fun _ _ h => h.elim) inside log
      have f' := fclose_stepInv w pre entry.enter entry.agrees entry.running entry.only ranked
        hE inv0 entry.kernel preEq.symm readyA inside rankTrace ⟨phys.1, phys.2, kf⟩ retOk go
      exact ⟨⟨f'.1, f'.2.1⟩, f'.2.2⟩
    pipes := fun inside log _ phys kf => by
      obtain ⟨_, rankTrace⟩ := scopedRank_of_interior w (fcloseTraceContract l.tid) pre entry.enter
        entry.agrees entry.running entry.only ranked (fun _ _ h => h.elim) inside log
      exact fclose_pipes rankTrace phys.2 kf
    observeOther := fun inside _ rank _ _ _ go => fclose_observeOther w inside rank go
    replyArmed := fun _ _ rank _ _ go _ => fclose_replyArmed rank go
    notStop := fun inside => (fclose_siteFacts_and_notStop w inside).2
    interior := fun inside => (fclose_siteFacts_and_notStop w inside).1
    retOutside := fun inside run ret =>
      fclose_retOutside w readyA frame.outside (by rw [← argsEq, ← preEq]; exact entry.enter)
        entry.agrees entry.running preEq.symm hfloorFree htopFree inside run ret
    reads := fun inside log _ phys kf => by
      obtain ⟨_, rankTrace⟩ := scopedRank_of_interior w (fcloseTraceContract l.tid) pre entry.enter
        entry.agrees entry.running entry.only ranked (fun _ _ h => h.elim) inside log
      exact fclose_reads rankTrace phys.2 kf
    calls := fun inside log _ _ kf => by
      obtain ⟨_, rankTrace⟩ := scopedRank_of_interior w (fcloseTraceContract l.tid) pre entry.enter
        entry.agrees entry.running entry.only ranked (fun _ _ h => h.elim) inside log
      exact fclose_calls rankTrace kf
  }

end ProvableZdr.Llama2c.Parts.Checkpoint
