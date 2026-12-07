import ProvableZdr.Llama2c.Parts.Checkpoint.MapperCut.Stack

namespace ProvableZdr.Llama2c.Parts.Checkpoint.MapperCut

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointReadObligations Img

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

open Llama2c.Main.BuildTokenizerSampler Mallocng

theorem slot {l ds0 H0 ds s H} (f : ReaderFrame l ds0 H0 .mapped ds s)
    (sp : reg s .rsp = readerSp l ds0 - 96)
    (main : MainLocalsMem l H s (readerSp l ds0 + 24))
    (files : CheckpointFiles l H s (readerSp l ds0 + 24))
    (classifier : reg s .rcx = 0)
    (fd : memLoad s.external (readerSp l ds0 + 104 + 264) 32 = 3)
    (len : memLoad s.external (readerSp l ds0 + 104 + 280) 64 = BitVec.ofNat 64 Llama2c.ckptLen)
    (prov : let p := memLoad s.external (readerSp l ds0 + 104 + 272) 64
      p.toNat % 4096 = 0 ∧ p.toNat + 7160352768 ≤ Memory.userLimit ∧
      (∀ r ∈ (heapEnv l).foreign, NumDisjoint (p,7160352768) r) ∧
      (∀ r ∈ H.regions, NumDisjoint (p,7160352768) r.range) ∧ Readable s.external p 7160352768)
    (gs : Readable s.external 0x417324 4 ∧ memLoad s.external 0x417324 32 = 64)
    (control : Prelude.Execution.CallingConvention.mxcsrControlBits ((argsOf (LinuxUser.Machine.ThreadContext.capture s))[39].get 32) =
      Prelude.Execution.CallingConvention.mxcsrControlBits 0x1f80) :
    WeightsSlot l ds H s := by
  let p := readerSp l ds0
  change reg s .rsp = p-96 at sp
  have b : reg s .rsp + 120 = p+24 := by rw [sp]; bv_omega
  have t : reg s .rsp + 200 = p+104 := by rw [sp]; bv_omega
  refine ⟨?_,?_,f.mapperReceipts,?_,?_,?_,classifier,?_,?_,?_,?_,gs,control⟩
  · rw [b]; exact main
  · rw [b]; exact files
  · have v := pushes f (.r12,32) (by decide)
    rw [f.cut0.extra.steps] at v
    rw [show reg s .rsp + 64 = p-32 by rw [sp]; bv_omega]
    exact v
  · have v := pushes f (.r13,24) (by decide)
    rw [f.cut0.extra.seed] at v
    rw [show reg s .rsp + 72 = p-24 by rw [sp]; bv_omega]
    exact v
  · have v := pushes f (.r14,16) (by decide)
    rw [f.cut0.extra.options] at v
    rw [show reg s .rsp + 80 = p-16 by rw [sp]; bv_omega]
    exact v
  · rw [t]
    exact prov.2.2.2.2.sub (Nat.le_refl _) (Nat.add_le_add_left (by decide +kernel : Llama2c.ckptLen ≤ 7160352768) _)
  · rw [t]; exact fd
  · rw [t]; exact len
  · rw [t]; exact prov

end ProvableZdr.Llama2c.Parts.Checkpoint.MapperCut
