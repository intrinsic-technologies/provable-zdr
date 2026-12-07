import ProvableZdr.Llama2c.Musl.Fmt.Print.WriteEdges
import ProvableZdr.Llama2c.Musl.Fmt.Print.FittingWriter

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Stdio

/-- Fitting writes have the same instruction bound for every timer state.
    The legacy calls contract requires a quiet entry store. -/
def fittingWriter (requireQuiet : Bool) : CallsSpec true :=
  { fittingWriterSpec with
    pre := fun c v m =>
      c.Holds v m ∧ Fwritex.FittingRoom c ∧ (if requireQuiet then NoArmedTimer m else True) }

theorem fittingWithinLimit (requireQuiet : Bool) (limit : Nat) :
    ∀ (c d : Call), (fittingWriter requireQuiet).size c≤limit → (fittingWriter requireQuiet).pre c d.args d.mem →
      ∃ o, ExecWithin Img.image (10*limit+73) (WriteAction.direct.entry d.args d.mem []) o ∧ (fittingWriter requireQuiet).post c o [] := by
  intro c d size ⟨⟨args,mem⟩,room,_⟩
  obtain ⟨t,o,entered,run,post⟩ := Fwritex.fittingWithin c c.args c.mem ⟨⟨rfl,rfl⟩,room⟩
  rw [Thread.enterFn_of_func Fwritex.lookup,Thread.enter_of_func Fwritex.lookup] at entered
  obtain rfl := Option.some.inj entered
  change (Fwritex.count c).toNat≤limit at size
  have dir := writerDirection (by rfl) run
  change (∃ o, ExecWithin Img.image (10*limit+73) (Fwritex.block 0 Img.Fn.__fwritex.b0 d.args d.mem []) o ∧ _)
  rw [args,mem]; exact ⟨o,run.mono (by change 10*(Fwritex.count c).toNat+73≤10*limit+73; omega),post,dir,rfl⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
