import ProvableZdr.Gate.Census.Prov.FixedTable

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86.Syntax

set_option maxRecDepth 8192

private def drawRow (pc : Nat) : Case :=
  if pc = 0x401450 ∨ pc = 0x401458 then {values := drawRegisters}
  else if pc = 0x401453 then drawCase pc else regionCase pc drawRegisters

private theorem drawEntries {pc} (member : pc ∈ retryBody) : casesAt pc = [drawRow pc] := by
  have checked : ∀ n ∈ retryBody, (wrapperState n).isNone ∧ n ∉ sessionBlock ∧
      (n ∈ drawPrelude ↔ n = 0x401453) := by decide +kernel
  obtain ⟨ordinary, outside, move⟩ := checked _ member
  simp [casesAt, drawRow, Option.isNone_iff_eq_none.mp ordinary, outside, move, member]
  by_cases head : pc = 0x401450 ∨ pc = 0x401458 <;> by_cases call : pc = 0x401453 <;> simp_all

def DrawValues (ctx : ThreadContext) : Prop :=
  ctx.get .rsp = 0x4479d0 ∧ ctx.get .rbp = 0x4479f0 ∧
    ctx.get .r12 = 0x447ac8 ∧ ctx.get .r13 = 0x447bb8

private theorem drawValueFacts {h s ctx} :
    (∀ f ∈ drawRegisters, f.Holds h s ctx) ↔ DrawValues ctx := by
  simp only [drawRegisters,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,exactValue_iff]
  constructor
  · rintro ⟨sp,r13,bp,r12⟩
    exact ⟨BitVec.toNat_inj.mp sp,BitVec.toNat_inj.mp bp,BitVec.toNat_inj.mp r12,BitVec.toNat_inj.mp r13⟩
  · rintro ⟨sp,bp,r12,r13⟩
    exact ⟨sp ▸ rfl,r13 ▸ rfl,bp ▸ rfl,r12 ▸ rfl⟩

theorem retryRegisters_of_table {h s ctx} (member : ctx.RIP.toNat ∈ retryBody)
    (facts : HoldsAt gateTable h s ctx) : ctx.get .rsp = 0x4479d0 ∧ ctx.get .rbp = 0x4479f0 ∧
    ctx.get .r12 = 0x447ac8 ∧ ctx.get .r13 = 0x447bb8 := by
  obtain ⟨c, hit, vals, _⟩ := cases_of_table facts
  rw [drawEntries member] at hit
  obtain rfl := List.mem_singleton.mp hit
  apply drawValueFacts.mp
  intro f listed
  apply vals
  unfold drawRow
  split
  · exact listed
  · split
    next caller =>
      rw [caller]
      exact List.mem_append_left [exactValue .rdi (Control.phaseSP+0x20)] listed
    next => exact listed

theorem drawLanding {h s ctx} (reached : ReleasePC.reached ctx.RIP.toNat = true)
    (member : ctx.RIP.toNat ∈ retryBody) (ordinary : ctx.RIP.toNat ≠ 0x401453)
    (regs : DrawValues ctx) : HoldsAt gateTable h s ctx := by
  have quiet : ∀ p ∈ retryBody, (pointerStoreAt p).isNone := by decide +kernel
  apply table_of_operands (Option.isNone_iff_eq_none.mp (quiet _ member))
  refine ⟨[drawRow ctx.RIP.toNat], by simp [operandTable,reached,drawEntries member], _, List.mem_cons_self, ?_⟩
  unfold drawRow
  split
  · exact ⟨drawValueFacts.mpr regs,by simp,by simp⟩
  · exact ⟨drawValueFacts.mpr regs,(fixedCase_holds _ _ _ _).2⟩

private def sessionRow (pc : Nat) :=
  if pc ∈ sessionBlock then sessionCaseAt pc else regionCase pc (sessionValues pc)

private theorem sessionEntries {pc} (member : pc ∈ sessionIngress) : casesAt pc = [sessionRow pc] := by
  have checked : ∀ n ∈ sessionIngress, n ≠ 0x401450 ∧ n ≠ 0x401458 ∧
      (wrapperState n).isNone ∧ n ∉ drawPrelude ∧ n ∉ retryBody := by decide +kernel
  obtain ⟨a,b,ordinary,early,retry⟩ := checked _ member
  simp [casesAt, sessionRow, a, b, Option.isNone_iff_eq_none.mp ordinary, early, retry, member]
  split <;> rfl

theorem sessionRow_rbx {pc h s ctx} :
    (sessionRow pc).Holds h s ctx → ctx.get .rbx = 0x44e040 := by
  unfold sessionRow
  split
  · intro holds
    have listed : exactValue .rbx 0x44e040 ∈ (sessionCaseAt pc).values := by
      have sessionBase : FixedObject.session.bounds.1 = 0x44e040 := by decide
      simp [sessionCaseAt, sessionCase, sessionBase]
    exact BitVec.toNat_inj.mp (exactValue_iff.mp (holds.1 _ listed))
  · intro holds
    exact BitVec.toNat_inj.mp (exactValue_iff.mp (holds.1 _ List.mem_cons_self))

private theorem sessionRow_holds {pc h s ctx} (base : ctx.get .rbx = 0x44e040)
    (extra : ∀ f ∈ sealValues pc, f.Holds h s ctx) : (sessionRow pc).Holds h s ctx := by
  unfold sessionRow
  split
  · have oldCase : (sessionCase pc).Holds h s ctx := sessionCase_iff.mpr base
    refine ⟨?_, oldCase.2.1, oldCase.2.2⟩
    · intro f hit
      simp only [sessionCaseAt] at hit
      rcases List.mem_append.mp hit with oldValue | new
      · exact oldCase.1 _ oldValue
      · exact extra f new
  · refine ⟨?_, (fixedCase_holds _ _ _ _).2⟩
    intro f hit
    rcases List.mem_append.mp hit with old | new
    · obtain rfl := List.mem_singleton.mp old
      apply exactValue_iff.mpr
      rw [base]
      decide
    · exact extra f new

theorem sessionCaseAt_holds {pc h s ctx} (base : ctx.get .rbx = 0x44e040)
    (extra : ∀ f ∈ sealValues pc, f.Holds h s ctx) : (sessionCaseAt pc).Holds h s ctx := by
  have baseCase : (sessionCase pc).Holds h s ctx := sessionCase_iff.mpr base
  refine ⟨?_, baseCase.2.1, baseCase.2.2⟩
  intro f hit
  simp only [sessionCaseAt] at hit
  rcases List.mem_append.mp hit with oldValue | new
  · exact baseCase.1 _ oldValue
  · exact extra f new

private def sessionPointerOK (pc : Nat) : Bool :=
  match pointerStoreAt pc with
  | none => true
  | some site => match site.kind with
    | .regDisp r d w => decide (r.val = 3 ∧ d.toNat + w ≤ FixedObject.session.objectBound.capacity) &&
        site.alternatives.any (fun alt => alt.caller.isNone && alt.object == FixedObject.session.objectBound)
    | _ => false

private theorem sessionPointerRows : sessionIngress.all sessionPointerOK = true := by decide +kernel

theorem sessionIngressLanding {h s ctx} (reached : ReleasePC.reached ctx.RIP.toNat = true)
    (to_ : ctx.RIP.toNat ∈ sessionIngress) (base : ctx.get .rbx = 0x44e040)
    (extra : ∀ f ∈ sealValues ctx.RIP.toNat, f.Holds h s ctx := by simp [sealValues]) :
    HoldsAt gateTable h s ctx := by
  have operand : HoldsAt operandTable h s ctx :=
    ⟨[sessionRow ctx.RIP.toNat], by simp [operandTable,reached,sessionEntries to_], _, List.mem_cons_self,
      sessionRow_holds base extra⟩
  cases found : pointerStoreAt ctx.RIP.toNat with
  | none => exact table_of_operands found operand
  | some site =>
    have checked := List.all_eq_true.mp sessionPointerRows _ to_
    simp only [sessionPointerOK,found] at checked
    cases kind : site.kind <;> simp only [kind,Bool.and_eq_true,decide_eq_true_eq] at checked <;> try contradiction
    case regDisp r d w =>
      obtain ⟨⟨reg,fits⟩,alts⟩ := checked
      obtain rfl : r = (3 : Fin 16) := Fin.ext reg
      obtain ⟨alt,listed,ok⟩ := List.any_eq_true.mp alts
      simp only [Bool.and_eq_true] at ok
      obtain ⟨plain,obj⟩ := ok
      obtain ⟨caller,object⟩ := alt
      change caller.isNone = true at plain
      obtain rfl := Option.isNone_iff_eq_none.mp plain
      obtain rfl : object = FixedObject.session.objectBound := beq_iff_eq.mp obj
      apply table_of_pointer found listed _ operand
      exact ⟨by simp [PointerAlternative.Case],fun p hit => by
        obtain rfl := List.mem_singleton.mp hit
        rw [kind]
        exact sessionDispCovers fits base,by simp [PointerAlternative.Case]⟩

theorem sessionIngressBase_of_table {h s ctx} (member : ctx.RIP.toNat ∈ sessionIngress)
    (facts : HoldsAt gateTable h s ctx) : ctx.get .rbx = 0x44e040 := by
  obtain ⟨c,hit,holds⟩ := cases_of_table facts
  rw [sessionEntries member] at hit
  obtain rfl := List.mem_singleton.mp hit
  exact sessionRow_rbx holds

end ProvableZdr.Gate.Proof.Census.Prov
