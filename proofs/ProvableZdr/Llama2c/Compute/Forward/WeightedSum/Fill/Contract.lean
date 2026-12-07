import ProvableZdr.Llama2c.Compute.Forward.WeightedSum.Fill.Entry
import ProvableZdr.Llama2c.Compute.Forward.Run.Contract

namespace ProvableZdr.Llama2c.Compute.Forward.WeightedSum.Fill
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img
open Musl.Stdio.FileClear (block lookup)

/-- Every 512-byte fill at block 78 executes the linked memset within 85
    instructions, across all 16 possible destination alignments. -/
theorem within : SatisfiesWithin image "memset" (Clear.spec code) (fun _ => 85) := by
  rintro c _ _ ⟨⟨rfl,rfl⟩,ret,map,df,count,zero,write,apart⟩
  have e : Entry c := ⟨ret,map,df,count,zero,write,apart⟩
  obtain ⟨v,m,off,start,live,covered,small⟩ := enter e
  have nz : 0<(512-off)/8 := by omega
  let repaint := (512-off)/8 - 1
  have eq : repaint+1=(512-off)/8 := by unfold repaint; omega
  obtain ⟨w,n,move,regs,bytes⟩ := loop e repaint off v m (eq.symm ▸ live) covered (by rw [eq]; omega)
  obtain ⟨o,last,post⟩ := finish e regs bytes (by rw [eq]; omega)
  refine ⟨_,o,?_,((start.trans move).exec last).mono (by change (19 + (repaint+1)) + 2 ≤ 85; unfold repaint; omega),post⟩
  rw [Thread.enterFn_of_func lookup]; rfl

/-- The frozen image supplies every linked computation used by forward. -/
theorem forward : SatisfiesWithin image "forward" Run.spec (Run.bound 85) := Run.within within

theorem compute (rest : Sym → PureSpec) : ∀ f∈["quantize","matmul","forward"], (Run.specs 85 rest f).holds image f :=
  Run.contracts within rest

end ProvableZdr.Llama2c.Compute.Forward.WeightedSum.Fill
