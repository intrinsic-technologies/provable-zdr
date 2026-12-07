import ProvableZdr.Llama2c.ReadCheckpoint.Plan
import ProvableZdr.Llama2c.Musl.Stdio.FreadRegular

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio

/-- Block 2's FILE move and argument setup leave fopen's direction bit intact. -/
theorem Fread1Args.df {v w} (args : Fread1Args v w) : w[22]=v[22] :=
  args.2.2.2.2.2.2.get 22 (by decide) (by decide)

theorem FreadArgs.df {dst size v w} (args : FreadArgs dst size v w) : w[22]=v[22] :=
  args.2.2.2.2.2.get 22 (by decide) (by decide)

/-- Across the two tests and the argument moves between successive header
reads, the next real fread receives the clear bit from the previous return. -/
theorem nextReadDF {c o rs changed w x y dst size}
    (post : Fread.regularSpec.post c o rs) (first : RegistersKeptBut [19] o.values w)
    (second : RegistersKeptBut changed w x) (keeps : 22 ∉ changed) (args : FreadArgs dst size x y) :
    y[22].get 1=0 := by
  rw [args.df,second.get 22 (by decide) keeps,first.get 22 (by decide) (by decide)]
  exact Fread.regular_df post

end ProvableZdr.Llama2c.ReadCheckpoint
