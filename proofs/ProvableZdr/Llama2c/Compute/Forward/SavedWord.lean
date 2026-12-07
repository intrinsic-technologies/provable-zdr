import ProvableZdr.Llama2c.Compute.Forward.Projection.Preserve

namespace ProvableZdr.Llama2c.Compute.Forward
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- A saved word and the precise suffix frame since it held that value. -/
def SavedWord (n : KernelData) (addr value : BitVec 64) (suffix : List Range) : Prop :=
  ∃ k, AllInjective k ∧ Readable k addr 8 ∧ memLoad k addr 64=value ∧ KeptBytes k n suffix

theorem SavedWord.after {m n addr value S T} (p : SavedWord m addr value S) (f : KeptBytes m n T) :
    SavedWord n addr value (S ++ T) := by
  obtain ⟨k,i,r,h,g⟩ := p
  exact ⟨k,i,r,h,g.trans f⟩

theorem SavedWord.load {n addr value S} (p : SavedWord n addr value S) (keep : Projection.Outside (addr,8) S) :
    memLoad n addr 64=value := by
  obtain ⟨k,i,r,h,g⟩ := p
  exact (g.load_disj (a:=addr) (n:=64) i r.1 keep).trans h

end ProvableZdr.Llama2c.Compute.Forward
