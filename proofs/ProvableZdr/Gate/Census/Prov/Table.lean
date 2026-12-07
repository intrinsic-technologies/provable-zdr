import ProvableZdr.Gate.Census.Prov.SessionBounds
import ProvableZdr.Gate.Census.Prov.WrapperTable
import ProvableZdr.Gate.Census.Prov.Regions
import ProvableZdr.Gate.Census.Prov.PointerColumns

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86.Syntax

def fixedCase (pc : Nat) : Case := Id.run do
  let some (_, a, width) := fixedRows.find? (fun p => p.1 == pc) | return {}
  let some obj := fixedObjects.find? (fun o => o.fits a width) | return {}
  return { stores := [(.const (BitVec.ofNat 64 a) width, obj.objectBound)] }

def drawRegisters : List ValueFact :=
  [exactValue .rsp Control.phaseSP, exactValue .r13 (Control.phaseSP + 0x1e8),
   exactValue .rbp (Control.phaseSP + 0x20), exactValue .r12 (Control.phaseSP + 0xf8)]

def drawPrelude : List Nat := [0x401434, 0x40143a, 0x40143f, 0x401447, Wrappers.drawArgumentMove.next]

def drawBindings (pc : Nat) : List (Reg × Nat) :=
  let addresses : List (Reg × Nat) := [(.rsp, Control.phaseSP), (.r13, Control.phaseSP + 0x1e8),
    (.rbp, Control.phaseSP + 0x20), (.r12, Control.phaseSP + 0xf8)]
  let initialized := if pc = 0x40142c then 1 else if pc = 0x401434 ∨ pc = 0x40143a then 2
    else if pc = 0x40143f then 3 else 4
  if pc = Wrappers.drawArgumentMove.next then addresses ++ [(Wrappers.drawArgumentMove.dest, Control.phaseSP + 0x20)]
  else addresses.take initialized ++ (if pc ∈ [0x40143a, 0x40143f, 0x401447] then [(.r15, 8)] else [])

def drawCase (pc : Nat) : Case :=
  {values := (drawBindings pc).map fun (r, n) => exactValue r n}

def regionCase (pc : Nat) (values : List ValueFact) : Case :=
  { (fixedCase pc) with values }

def sessionRegister : List ValueFact := [exactValue .rbx FixedObject.session.bounds.1]

def exactWord (slot : Slot) (word : Nat) : ValueFact :=
  ⟨.spill slot, [⟨.base (.constant word), 0, 0⟩]⟩

def sessionWord : ValueFact := exactWord ⟨.phase, 0x5e0⟩ 0x44e040

def sealWord : ValueFact := exactWord ⟨.phase, 0x1c8⟩ 0x5510f1

def sealR15 : ValueFact := exactValue .r15 0x5510f1

def sealValues (pc : Nat) : List ValueFact :=
  (if pc ∈ sealR15Sites then [sealR15] else []) ++
    (if pc ∈ sealSpillSites then [sealWord] else [])

def sessionValues (pc : Nat) : List ValueFact := sessionRegister ++ sealValues pc

def sessionCaseAt (pc : Nat) : Case :=
  {sessionCase pc with values := (sessionCase pc).values ++ sealValues pc}

/-- The instruction assertions currently supplied by the wrapper, retry and
fixed-store classes. Membership is a separate obligation from preservation. -/
def casesAt (pc : Nat) : List Case :=
  if pc = 0x401450 ∨ pc = 0x401458 then [{values := drawRegisters}]
  else match wrapperState pc with
    | some w => wrapperCases w
    | none => if pc ∈ sessionBlock then [sessionCaseAt pc]
      else if pc ∈ drawPrelude then [drawCase pc]
      else if pc ∈ retryBody then [regionCase pc drawRegisters]
      else if pc ∈ sessionIngress then [regionCase pc (sessionValues pc)]
      else if pc ∈ sealSpillSites then [regionCase pc ([sessionWord] ++ sealValues pc)]
      else if pc ∈ spillLive then [regionCase pc ([sessionWord] ++ sealValues pc)]
      else if pc ∈ sealR15Sites then [regionCase pc (sessionValues pc)]
      else [fixedCase pc]

/-- The register, spill and fixed-address columns shared by the step proofs. -/
def operandTable : Table := fun pc =>
  if ReleasePC.reached pc then some (casesAt pc) else none

def gateTable : Table := fun pc =>
  if ReleasePC.reached pc then some (pointerCases pc (casesAt pc)) else none

theorem cases_of_table {h s ctx} (facts : HoldsAt gateTable h s ctx) :
    ∃ c ∈ casesAt ctx.RIP.toNat, c.Holds h s ctx := by
  obtain ⟨cs, row, more⟩ := facts
  simp only [gateTable] at row
  split at row
  · cases row
    obtain ⟨c,hit,ok⟩ := more
    exact pointerCases_base hit ok
  · contradiction

theorem gateTable_row {pc} (absent : pointerStoreAt pc = none) : gateTable pc = operandTable pc := by
  simp [gateTable,operandTable,pointerCases,absent]

theorem table_of_operands {h s ctx} (absent : pointerStoreAt ctx.RIP.toNat = none)
    (facts : HoldsAt operandTable h s ctx) : HoldsAt gateTable h s ctx := by
  obtain ⟨cs,row,more⟩ := facts
  exact ⟨cs,(gateTable_row absent).trans row,more⟩

theorem table_of_pointer {h s ctx site alt} (found : pointerStoreAt ctx.RIP.toNat = some site)
    (listed : alt ∈ site.alternatives) (ok : (alt.Case site.kind).Holds h s ctx)
    (base : HoldsAt operandTable h s ctx) : HoldsAt gateTable h s ctx := by
  obtain ⟨rows,source,c,hit,holds⟩ := base
  simp only [operandTable] at source
  split at source
  next reached =>
    cases source
    refine ⟨pointerCases ctx.RIP.toNat (casesAt ctx.RIP.toNat),by simp [gateTable,reached],
      c.join (alt.Case site.kind),?_,Case.join_iff.mpr ⟨holds,ok⟩⟩
    simp only [pointerCases,found]
    exact List.mem_flatMap.mpr ⟨c,hit,List.mem_map_of_mem listed⟩
  next => contradiction

theorem pointerStore_of_table {h s ctx site} (facts : HoldsAt gateTable h s ctx)
    (found : pointerStoreAt ctx.RIP.toNat = some site) :
    ∃ alt ∈ site.alternatives, alt.object.Covers site.kind h s ctx ∧
      ∀ call ∈ alt.caller.toList, (returnGuard 0 call).Holds h s ctx := by
  obtain ⟨cs,row,c,hit,ok⟩ := facts
  simp only [gateTable] at row
  split at row
  · cases row
    exact pointerCases_select found hit ok
  · contradiction

theorem noPointerAtIssue {pc} (site : pc ∈ CallSetup.syscallPCs) : pointerStoreAt pc.toNat = none :=
  Option.isNone_iff_eq_none.mp ((show ∀ n ∈ CallSetup.syscallPCs.map BitVec.toNat,
    (pointerStoreAt n).isNone by decide +kernel) _ (List.mem_map_of_mem site))

end ProvableZdr.Gate.Proof.Census.Prov
