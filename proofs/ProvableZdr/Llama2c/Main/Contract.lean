import ProvableZdr.Llama2c.Main.Argv.Transformer
import ProvableZdr.Llama2c.Main.LegPlans.Chain

namespace ProvableZdr.Llama2c.Main
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.main
open LegPlans (Plan Callees)

/-- All parser permissions and callee admissions belong to this individual
    activation. The transition out of the parser receives its concrete write
    sequence, final registers and reached machine state. -/
structure Ready (S : Callees) (p : Plan) : Prop where
  argv : Argv.Ready p.caller
  scratchApart : Apart p.caller.mem (Argv.sp p.caller) 4 (Argv.sp p.caller-8672) 8664
  unitFloat : Readable p.caller.mem 0x4137a0 4 ∧ memLoad p.caller.mem 0x4137a0 32=0x3f800000
  unitApart : ∀ r∈Argv.ranges p.caller 5, Apart p.caller.mem 0x4137a0 4 r.1 r.2
  parsed : ∀ v m, Argv.At p.caller 5 v m → p.holds (some .transformer) v m []
  run : LegPlans.Ready S p

noncomputable def spec (S : Callees) : CallsSpec true where
  Ctx := Plan
  pre p v m := p.caller.Holds v m ∧ Ready S p
  size p := p.limit
  post := LegPlans.normal
  exit p := p.exits
  faultMap := some Img.instrs.knows
  fault K p := p.faults K

/-- Execute main from its linked entry. Ordinary exits return zero to the
    runtime with all six saved registers restored. A stopped callee or a
    certified store fault retains the complete ordered prefix of replies. -/
theorem contract {S : Callees} (sat : S.Sat) : SatisfiesCalls Img.image "main" (spec S) := by
  intro limit
  refine ⟨678+LegPlans.price S limit LegPlans.releaseSites,?_⟩
  intro p v m size ready outer
  obtain ⟨⟨rfl,rfl⟩,h⟩ := ready
  have enter : Thread.enterFn Img.image "main" p.caller.args p.caller.mem outer =
      some ((block 0 (b0 Img.place_main) p.caller.args p.caller.mem).withStack outer) := by
    rw [Thread.enterFn_of_func lookup,Thread.enter_of_func lookup]; rfl
  refine ⟨_,enter,?_⟩
  intro K L tid cur alone α obs acc
  obtain ⟨w,k,parsed⟩ := Argv.parsed h.argv
  obtain ⟨j,cap,steps⟩ := parsed.path
  have initial : CallsTaskEntry p.caller.mem tid := ⟨cur,alone⟩
  have current : CallsTaskEntry k tid := by
    change CallsTaskEntry (Argv.head 5 w k).cursor.store tid
    rw [stepsN_store steps]; exact initial.of_tasks rfl rfl
  have game := LegPlans.chain (L:=L) (Q:=CallsEnd (K:=K) Img.image (spec S) p outer tid obs acc) (base:=acc)
    sat h.run size outer
    (fun o u rs ret post => CallsEnd.of_returnThread ret post rfl)
    (fun u rs stop exit => .inl (.inr ⟨stop,rs,exit,rfl⟩))
    (fun u rs cert fault => .inr ⟨cert,rs,fault,rfl⟩)
    LegPlans.releaseRoute (h.parsed w k parsed) current
    (fun _ => Argv.transformerLayout parsed h.argv h.scratchApart h.unitFloat h.unitApart)
  have past := steps.append outer
  apply (CallsInvariant.steps (fun loc => loc.enterFn enter) past (by simpa [callsObserved,Argv.head,LegPlans.point,LegPlans.Site.start,LegPlans.Site.label,LegPlans.Site.body,block,Thread.withStack] using game)).mono
  change j+LegPlans.price S limit LegPlans.releaseSites≤678+LegPlans.price S limit LegPlans.releaseSites
  exact Nat.add_le_add_right cap _

end ProvableZdr.Llama2c.Main
