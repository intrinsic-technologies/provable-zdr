import ProvableZdr.Llama2c.BuildTokenizer.BufferedFault

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine.NullRead
open X86 X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio FreadNull

/-- A buffered read to zero reaches MOVSB or REP MOVSQ before any new
    read syscall. The accepted timer history describes the actual fault store. -/
noncomputable def bufferedSpec : CallsSpec true where
  faultMap := some instrs.knows
  Ctx := Call
  pre c v m := c.Holds v m ∧ BufferedReady c
  post _ _ _ := False
  fault _ c _ u rs := rs = [] ∧ Thread.pc image u = some (selected c).pc ∧ TimersExpired (faultStore c) u.cursor.store

theorem bufferedBudget (limit : Nat) : CallsBudgetAt image "fread" bufferedSpec limit 48 := by
  rintro c _ _ _ ⟨⟨rfl,rfl⟩,h⟩ frames
  change Call at c
  obtain ⟨t,u,en,⟨n,bound,walk⟩,mem,pc,fault⟩ := bufferedPath h frames
  refine ⟨t,en,?_⟩
  intro K L tid current only α obs acc
  have stop : CallsSegment L tid obs (CallsEnd (K:=K) image bufferedSpec c frames tid obs acc) 0 acc u := by
    apply CallReturn.afterExpiries
    intro k times
    have actual : TimersExpired (faultStore c) k := mem ▸ times
    obtain ⟨cert⟩ := fault tid current k actual
    exact CallsEnd.of_representedStoreFault rfl cert (rs:=[]) ⟨rfl,pc,actual⟩ (by simp [callsObserved])
  exact (CallsInvariant.steps (fun loc => loc.enterFn en) walk stop).mono (by omega)

theorem bufferedContract : SatisfiesCalls image "fread" bufferedSpec := fun n => ⟨48,bufferedBudget n⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine.NullRead
