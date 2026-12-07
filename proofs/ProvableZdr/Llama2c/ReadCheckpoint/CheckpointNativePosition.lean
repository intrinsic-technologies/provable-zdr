import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLibraryPC
import ProvableZdr.Llama2c.Musl.Stdio.LibraryWalk

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Composition.CallLegs Mallocng.ScratchDepth.Interior Img
open CheckpointLibraryPC (certificate)

private def beforeWeights (e : Entry KernelData) : Bool :=
  (0 :: Linux.Decode.tableVals e.fn.code.offsets).all (fun k => e.place.base + BitVec.ofNat 64 k != Cut.weights.pc)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
private theorem beforeChecked : entries.all (fun e => CheckpointLibraryPC.count e.fn.name == 0 || beforeWeights e) = true := by
  decide +kernel

private def weightsCertificate : ClosureCertificate where
  count := CheckpointLibraryPC.count
  blocks := certificate.blocks
  userPC _ addr := addr ≠ Cut.weights.pc
  addresses := by
    intro f e member found i
    obtain ⟨registered,name⟩ := Image.ofList_entry_eq_some found
    have ok := List.all_eq_true.mp beforeChecked _ registered
    simp only [Bool.or_eq_true,beq_iff_eq] at ok
    rcases ok with none | yes
    · exfalso; rw [name] at none; omega
    · exact bne_iff_ne.mp (List.all_eq_true.mp yes _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals _ i)))

theorem outsideWeights {l outer x} (loc : certificate.Location l.tid outer x) (ag : Agrees instrs.lifting x) :
    ¬ Here carry l .weights x.machine := by
  intro here
  have rip := here.1.1.rip
  cases loc with
  | user r inside => exact (weightsCertificate.runningPC ag r inside.fn) rip
  | pending _ _ _ atKernel => exact (by decide : Machine.syscallEntry ≠ Cut.weights.pc) (atKernel.symm.trans rip)

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative
