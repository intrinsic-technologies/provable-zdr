import ProvableZdr.Gate.CryptoBridge.AesGcm.ScalarProjection
import AesGcm.Proofs.CFG.Lift.Rules

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.CFG _root_.AesGcm.CFG.Lift
open LinuxUser LinuxUserProofs

/-- A status flag tracked by the lifted register map at this point. -/
def mappedFlag (ρ : RegMap) (f : StatusFlag) : Prop := ∃ i j, (i,j) ∈ ρ ∧ Reg.ofIndex i = .flag f

theorem map_inputs {ρ n R F} {ix : Vector (Fin n) (Reg.operands R F).length}
    (args : operandsOk ρ (Reg.operands R F) ix = true) {t k} (same : SameFlags (mappedFlag ρ) t k) :
    SameFlags (· ∈ F) t k := by
  intro f mem
  let L := Reg.operands R F
  obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp (mem_operands (R := R) mem)
  have member : (L[j], ix[j]) ∈ L.zip ix.toList :=
    List.mem_iff_getElem.mpr ⟨j, by simpa [L] using hj, by simp⟩
  simp only [operandsOk, List.all_eq_true, Bool.and_eq_true] at args
  obtain ⟨tr, key⟩ := args _ member
  exact same f ⟨_, _, RegMap.has_iff.mp key, (Reg.ofIndex_index tr).trans eq⟩

theorem at_mirror {ρ n} {vs : Values Value n} {r : RamState} {k : KernelState}
    (regs : At ρ vs r) (same : SameFlags (mappedFlag ρ) r k) : At ρ vs (withProcessFlags r k) := by
  intro i j hit
  obtain ⟨lt, hval⟩ := regs i j hit
  refine ⟨lt, hval.trans ?_⟩
  cases eq : Reg.ofIndex i <;> try rfl
  · rename_i f
    simp only [Reg.read, withProcessFlags_status, same f ⟨_, _, hit, eq⟩]
  · simp only [Reg.read, Operand.read, withProcessFlags, dfBit_store]

/-- Output values retained by the lifting rules have the same meaning in
the chosen RAM and in a RAM CPU with the process status flags. -/
def CommonOutputs (e : RamState → Effect) (cs : List Component) (outs : List (EffectPart × Nat))
    {n} (vs : Values Value n) (r : RamState) (k : KernelState) : Prop :=
  ∀ oj ∈ outs, EffectPart.Valid e cs oj.1 ∧ ∃ lt : oj.2 < n,
    vs[oj.2] = oj.1.value (e r) r ∧
    vs[oj.2] = oj.1.value (e (withProcessFlags r k)) (withProcessFlags r k)

private theorem flag_none [Bindings] {pc ib pre e R F cs} (spec : InstrSpec pc ib pre e R F cs)
    (r : RamState) (off : Component.flags ∉ cs) : (e r).flags = none := by
  cases h : (e r).flags with
  | none => rfl
  | some v =>
    exfalso
    apply off
    apply (spec.components r .flags rfl).mp
    exact Effect.mem_components.mpr (.inr (.inl ⟨by simp [h], rfl⟩))

/-- For an outgoing mapped flag, the remap either points at a checked SSA
result or carries an input bit across an instruction preserving flags. -/
theorem map_outputs [Bindings] {pc ib pre e R F cs} (spec : InstrSpec pc ib pre e R F cs)
    {ρ ρ' outs} (remap : RemapOk ρ outs cs ρ') {n} {vs : Values Value n}
    {r : RamState} {k : KernelState} (incoming : SameFlags (mappedFlag ρ) r k)
    (outsOK : CommonOutputs e cs outs vs r k) (f : StatusFlag) (used : mappedFlag ρ' f) :
    ∃ b, (e r).flag r f = some b ∧ (e (withProcessFlags r k)).flag (withProcessFlags r k) f = some b := by
  obtain ⟨i, j, hit, reg⟩ := used
  rcases remap i j hit with written | ⟨unchanged, prev⟩
  · rw [reg] at written
    obtain ⟨valid, _, left, right⟩ := outsOK _ written
    change ∀ s, ((e s).flag s f).isSome = true at valid
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (valid r)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (valid (withProcessFlags r k))
    have values := left.symm.trans right
    exact ⟨a, ha, by
      have eq : a = b := by
        simpa [EffectPart.ofReg, EffectPart.value, ha, hb, Value.truth_ofBool] using congrArg Value.truth values
      simpa [eq] using hb⟩
  · rw [reg] at unchanged
    have left := flag_none spec r unchanged
    have right := flag_none spec (withProcessFlags r k) unchanged
    refine ⟨(StatusFlags.ofRFLAGS r.RFLAGS).get f, ?_, ?_⟩
    · simp only [Effect.flag, left]
    · simp only [Effect.flag, right, withProcessFlags_status, incoming f ⟨_, _, prev, reg⟩]

/-- Push an interpreted SSA output while retaining both evaluations for the
subsequent instruction. The output index is the previous vector length. -/
theorem CommonOutputs.push {e cs outs n} {vs : Values Value n} {r k o v}
    (prev : CommonOutputs e cs outs vs r k) (valid : EffectPart.Valid e cs o)
    (left : v = o.value (e r) r) (right : v = o.value (e (withProcessFlags r k)) (withProcessFlags r k)) :
    CommonOutputs e cs (outs ++ [(o,n)]) (vs.push v) r k := by
  intro oj h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨ok, lt, a, b⟩ := prev oj h
    exact ⟨ok, Nat.lt_succ_of_lt lt, by simpa [Vector.getElem_push_lt lt] using a,
      by simpa [Vector.getElem_push_lt lt] using b⟩
  · obtain rfl := List.mem_singleton.mp h
    exact ⟨valid, Nat.lt_succ_self n, by simpa using left, by simpa using right⟩

theorem CommonOutputs.selected {e cs outs n} {vs : Values Value n} {r : RamState} {k} {small : Ram}
    (common : CommonOutputs e cs outs vs {r with external := small} k)
    (same : e {r with external := small} = e r) :
    ∀ oj ∈ outs, EffectPart.Valid e cs oj.1 ∧ ∃ h : oj.2 < n, vs[oj.2] = oj.1.value (e r) r := by
  intro oj hit
  obtain ⟨valid, lt, left, _⟩ := common oj hit
  rw [same] at left
  refine ⟨valid, lt, left.trans ?_⟩
  cases oj.1 <;> rfl

/-- The ordinary generator computes the same output in both register views of the
partial store. This includes the separately proved fresh flag forms. -/
theorem CommonOutputs.of_eval {e cs outs n L} {vs : Values Value n} {r k ρ o}
    (prev : CommonOutputs e cs outs vs r k) (valid : EffectPart.Valid e cs o)
    (regs : At ρ vs r) (same : SameFlags (mappedFlag ρ) r k)
    {eval : Values Value L → Ram → Value} {ix : Vector (Fin n) L}
    (value : ∀ t, At ρ vs t → eval (vs.select ix) t.external = o.value (e t) t) :
    CommonOutputs e cs (outs ++ [(o,n)]) (vs.push (eval (vs.select ix) r.external)) r k :=
  prev.push valid (value r regs) (value _ (at_mirror regs same))

/-- A concrete remap determines precisely which outgoing bits must agree.
Every newly produced bit is justified by its actual SSA output. -/
theorem ScalarTransport.projected_map [Bindings] {pre e q pc ib R F cs} (transport : ScalarTransport pre e q)
    (spec : InstrSpec pc ib pre e R F cs) {ρ ρ' outs} (remap : RemapOk ρ outs cs ρ')
    {n} {ix : Vector (Fin n) (Reg.operands R F).length} (args : operandsOk ρ (Reg.operands R F) ix = true)
    {vs : Values Value n} {r : RamState} {small : Ram} {k : KernelState}
    (guard : pre {r with external := small}) (ext : ExtendsStore small r.external)
    (acc : OperandAccess {r with external := small} k (e {r with external := small}))
    (df : dfBit r.RFLAGS = dfBit k.RFLAGS) (incoming : SameFlags (mappedFlag ρ) r k)
    (common : CommonOutputs e cs outs vs {r with external := small} k) (i : StepInputs) :
    ProjectedEffects (mappedFlag ρ') r k (e r) (q (attemptState k i.bits)) := by
  have basic := transport.projected (live := fun _ => False) guard ext acc df spec.isLocal
    (map_inputs args incoming) (fun _ used => used.elim) i
  have raw : e {r with external := small} = e r := transport.ram _ _ guard ext
  have process := transport.kernel _ _ guard (acc.attempt i) df
  refine ⟨basic.rip, basic.writes, fun f used => ?_⟩
  obtain ⟨b, left, right⟩ := map_outputs (r := {r with external := small}) (k := k) spec remap incoming common f used
  refine ⟨b, ?_, ?_⟩
  · rw [raw] at left
    exact left
  · have mirror : withProcessFlags {r with external := small} (attemptState k i.bits) =
        withProcessFlags {r with external := small} k := rfl
    rw [← process, mirror]
    simpa only [Effect.flag, withProcessFlags_status] using right

end ProvableZdr.Gate.CryptoBridge.AesGcm
