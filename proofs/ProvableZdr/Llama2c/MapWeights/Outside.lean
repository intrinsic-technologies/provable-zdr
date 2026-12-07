import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointInterior

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Musl.Stdio Mallocng ScratchDepth ScratchDepth.Interior Img

private def offsetsOK (e : Entry KernelData) : Bool :=
  (0 :: Linux.Decode.tableVals e.fn.code.offsets).all (fun k => e.place.base + BitVec.ofNat 64 k != Cut.weightsBack.pc)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
private theorem offsetsChecked : entries.all
    (fun e => MallocReach.blockCount e.fn.name == 0 || offsetsOK e) = true := by decide +kernel

def mapperMallocPC : ClosureCertificate where
  count := MallocReach.blockCount
  blocks := MallocReach.certificate.blocks
  userPC _ addr := addr ≠ Cut.weightsBack.pc
  addresses := by
    intro f e member found i
    obtain ⟨registered,name⟩ := Image.ofList_entry_eq_some found
    have ok := List.all_eq_true.mp offsetsChecked _ registered
    simp only [Bool.or_eq_true,beq_iff_eq] at ok
    rcases ok with none | yes
    · exfalso; rw [name] at none; omega
    · exact bne_iff_ne.mp (List.all_eq_true.mp yes _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals _ i)))

theorem outsideWeightsBack {l entry start outer now x}
    (cert : mapperMallocPC.InteriorPC l entry start outer)
    (inside : AllocatorInterior l instrs entry start outer now x) : ¬Here carry l .weightsBack x.machine := by
  intro here
  have rip := here.1.1.rip
  obtain ⟨loc,pc⟩ := cert inside
  cases loc with
  | user r _ =>
    exact (pc r) (inside.physical.2 ▸ rip)
  | pending _ _ _ atKernel =>
    exact (by decide : Machine.syscallEntry ≠ Cut.weightsBack.pc) (atKernel.symm.trans rip)

end ProvableZdr.Llama2c.MapWeights
