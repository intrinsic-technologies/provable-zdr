import X86Proofs.Program.Execution

namespace Crypto
open X86 X86.Machine X86.UserProcess X86Proofs Prelude

/-- A property of the machine at an exact consumed-instruction count in a raw block. -/
def RawPrefix [Bindings] (b : ReturnBoundary) (start : RamState) (tick : Nat)
    (atState : RamState → Prop) : Prop :=
  ∃ actual, Advances b tick start actual ∧ atState actual

/-- Raw execution is deterministic at a fixed tick, including repeated visits to one PC. -/
theorem RawPrefix.atState [Bindings] {b start tick P actual}
    (observed : RawPrefix b start tick P) (reached : Advances b tick start actual) : P actual := by
  obtain ⟨s, run, property⟩ := observed
  have same := Option.some.inj (run.symm.trans reached)
  cases same
  exact property

theorem RawPrefix.map [Bindings] {b start tick} {P Q : RamState → Prop}
    (observed : RawPrefix b start tick P) (project : ∀ s, P s → Q s) : RawPrefix b start tick Q := by
  obtain ⟨s, run, property⟩ := observed
  exact ⟨s, run, project s property⟩

/-- Prefix counts compose across blocks and nested calls. -/
theorem RawPrefix.prepend [Bindings] {b start middle before tick P}
    (prefixRun : Advances b before start middle) (observed : RawPrefix b middle tick P) :
    RawPrefix b start (before + tick) P := by
  obtain ⟨s, run, property⟩ := observed
  exact ⟨s, prefixRun.trans run, property⟩

structure StoreOrigin where
  tick : Nat
  pc : BitVec 64
  base : Syntax.Reg
  displacement : BitVec 64
  width : Nat

/-- Register value at the physical instruction performing a base-plus-displacement store. -/
def StoreOrigin.Observed [Bindings] (site : StoreOrigin) (b : ReturnBoundary) (start : RamState)
    (value : BitVec 64) : Prop :=
  RawPrefix b start site.tick (fun s => s.RIP = site.pc ∧ s.regValue site.base = value)

end Crypto
