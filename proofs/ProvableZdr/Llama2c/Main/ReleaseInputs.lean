import ProvableZdr.Llama2c.Main.Contract
import ProvableZdr.Llama2c.Main.Argv.Geometry

namespace ProvableZdr.Llama2c.Main
open X86 X86Proofs LinuxUser LinuxUserProofs

theorem Argv.Geometry.builderFacts {c raw ptr} (g : Argv.Geometry c raw ptr) :
    Apart c.mem (Argv.sp c) 4 (Argv.sp c-8672) 8664 ∧
    (Readable c.mem 0x4137a0 4 ∧ memLoad c.mem 0x4137a0 32=0x3f800000) ∧
    ∀ r∈Argv.ranges c 5, Apart c.mem 0x4137a0 4 r.1 r.2 := by
  have lower := g.lower
  have upper := g.upper
  have valid := g.args.range
  have low : 9640≤c.rsp.toNat := by omega
  have spLow : (Argv.sp c).toNat+4≤Memory.userLimit := by unfold Argv.sp; bv_omega
  have scratch : Apart c.mem (Argv.sp c) 4 (Argv.sp c-8672) 8664 := by
    apply g.injective.apart spLow (by have := g.scratch.low; omega)
    apply Or.inr; unfold Argv.sp; bv_omega
  refine ⟨scratch,g.literals.unit,?_⟩
  intro r hr
  obtain ⟨left,right⟩ := Argv.rangeBounds c low (by decide : 5≤5) r hr
  exact g.injective.apart g.literals.unit.1.1 (by omega) (Or.inl (by change 0x4137a0+4≤r.1.toNat; omega))

/-- Construct every parser and first-builder premise of the public main
    contract from the layout at the C runtime's actual main activation. -/
theorem Ready.ofGeometry {S : LegPlans.Callees} {p : LegPlans.Plan} {raw ptr}
    (g : Argv.Geometry p.caller raw ptr) (argc : (word p.caller.args 7).setWidth 32=12)
    (fp : Temperature.Controls p.caller.args)
    (parsed : ∀ v m, Argv.At p.caller 5 v m → p.holds (some .transformer) v m [])
    (run : LegPlans.Ready S p) : Ready S p := by
  obtain ⟨scratch,one,fixed⟩ := g.builderFacts
  exact ⟨g.ready argc fp,scratch,one,fixed,parsed,run⟩

end ProvableZdr.Llama2c.Main
