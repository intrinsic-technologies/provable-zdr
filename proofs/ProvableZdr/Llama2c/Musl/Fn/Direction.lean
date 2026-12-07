import ProvableZdr.Llama2c.Basic.Common

namespace ProvableZdr.Llama2c
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser

/-- A leaf or tail transfer that also preserves DF. The memcpy calls used by musl cycle require DF to stay clear. -/
structure KeepDF (v w : Regs) : Prop where
  kept : Keep v w
  df : w[22] = v[22]

theorem KeepDF.trans {v w u : Regs} (a : KeepDF v w) (b : KeepDF w u) : KeepDF v u :=
  ⟨a.kept.trans b.kept, b.df.trans a.df⟩

def withDirection (s : FnSpec KernelData) (args : s.Ctx → Regs) : FnSpec KernelData :=
  { s with post := fun c o => s.post c o ∧ o.values[22] = (args c)[22] }

theorem withoutDirection {img f s args B} (h : SatisfiesWithin img f (withDirection s args) B) :
    SatisfiesWithin img f s B := by
  intro c v m pre
  obtain ⟨t, o, entry, run, post, _⟩ := h c v m pre
  exact ⟨t, o, entry, run, post⟩

end ProvableZdr.Llama2c
