import ProvableZdr.Gate.CryptoBridge.AesGcm.Body.ScalarProgram
import ProvableZdr.Gate.CryptoBridge.AesGcm.CheckedGuard
import ProvableZdr.Gate.CryptoBridge.AesGcm.ScalarStep

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.CFG _root_.AesGcm.CFG.Lift _root_.AesGcm.Proofs.Machine.LIR
open LinuxUser LinuxUserProofs

/-- Passing a block's arguments supplies the live entry register map of the
successor block. The old register map may track additional registers. -/
theorem block_arguments {n} [NeZero n] {ρ m} {vs : Values Value n} {r : RamState}
    (regs : At ρ vs r) (valid : maskLe m ρ.mask = true) :
    At (entryMap m) (vs.select (ρ.args n)) r := by
  intro i j hit
  obtain ⟨rfl, hi, used⟩ := mem_entryMap hit
  exact ⟨hi, regs.args valid _ hi used⟩

theorem block_flags {ρ m r k} (flags : SameFlags (mappedFlag ρ) r k) (valid : maskLe m ρ.mask = true) :
    SameFlags (mappedFlag (entryMap m)) r k := by
  rintro f ⟨i, j, hit, eq⟩
  obtain ⟨_, _, used⟩ := mem_entryMap hit
  obtain ⟨j', hit'⟩ := RegMap.testBit_mask (maskLe_spec valid i used)
  exact flags f ⟨_, _, hit', eq⟩

theorem entry_registers (w : Wrapper) (r : RamState) (watch : BitVec 64 → Prop) :
    At (entryMap (live (entryLabel w))) (lifted.locationOf (entryLabel w) (watchedRAM r watch)).arguments r := by
  intro i j hit
  obtain ⟨rfl, hi, _⟩ := mem_entryMap hit
  exact ⟨hi, (Vector.getElem_ofFn _).trans (reg_read_external _ _ _)⟩

theorem entry_flags (w : Wrapper) (r : RamState) (k : KernelState) :
    SameFlags (mappedFlag (entryMap (live (entryLabel w)))) r k := by
  have checked : (entryMap (live (entryLabel w))).all (fun ij => !(Reg.ofIndex ij.1).isFlag) = true := by
    cases w <;> decide +kernel
  rintro f ⟨i, j, hit, eq⟩
  have clear := List.all_eq_true.mp checked (i,j) hit
  simp [eq, Reg.isFlag] at clear

/-- The flags selected by the primitive's conditional branch are in its
current register map. -/
theorem condition_flags {cc ρ n r k} {ix : Vector (Fin n) (condReads cc).length}
    (ok : operandsOk ρ (condReads cc) ix = true) (flags : SameFlags (mappedFlag ρ) r k) :
    SameFlags (· ∈ condFlags cc) r k := by
  intro f mem
  have rd : Reg.flag f ∈ condReads cc := List.mem_map.mpr ⟨f, mem, rfl⟩
  obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp rd
  have pair : ((condReads cc)[j],ix[j]) ∈ (condReads cc).zip ix.toList :=
    List.mem_iff_getElem.mpr ⟨j, by simpa using hj, by simp⟩
  obtain ⟨tr, key⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ pair)
  exact flags f ⟨_, _, RegMap.has_iff.mp key, (Reg.ofIndex_index tr).trans eq⟩

/-- Retain an SSA output evaluated before an actual machine instruction. -/
theorem cursor_out [Bindings] {pc ib pre e R F cs ρ outs n k} (spec : InstrSpec pc ib pre e R F cs)
    (o : EffectPart) (valid : EffectPart.Valid e cs o)
    (sets : o.isFlag = true → R.any Reg.isFlag = false → ∀ s, (e s).flags.isSome = true)
    {ix : Vector (Fin n) (o.reads R F).length} (ok : operandsOk ρ (o.reads R F) ix = true)
    {vs : Values Value n} {r : RamState} (regs : At ρ vs r) (flags : SameFlags (mappedFlag ρ) r k)
    (common : CommonOutputs e cs outs vs r k) (code : CodeMap) :
    ∃ v, (Op.out pc e (o.reads R F) o).eval code (vs.select ix) r.external = some (v,r.external) ∧
      CommonOutputs e cs (outs ++ [(o,n)]) (vs.push v) r k := by
  refine ⟨_, rfl, common.of_eval valid regs flags (eval := fun args mem =>
    let s := Op.state pc (o.reads R F) args mem
    o.value (e s) s) (ix := ix) ?_⟩
  intro t related
  simp only [state_operands ok related pc, EffectPart.value_congr spec.isLocal spec.reads spec.closed spec.params o sets t]

theorem cursor_fresh [Bindings] {pc ib pre e R F cs ρ outs n k} (spec : InstrSpec pc ib pre e R F cs)
    (f : StatusFlag) (valid : EffectPart.Valid e cs (.flag f)) (fresh : FlagFresh F e f)
    (has : R.any Reg.isFlag = true)
    {ix : Vector (Fin n) (Reg.operands R F).length} (ok : operandsOk ρ (Reg.operands R F) ix = true)
    {vs : Values Value n} {r : RamState} (regs : At ρ vs r) (flags : SameFlags (mappedFlag ρ) r k)
    (common : CommonOutputs e cs outs vs r k) (code : CodeMap) :
    ∃ v, (Op.out pc e (Reg.operands R F) (.flag f)).eval code (vs.select ix) r.external = some (v,r.external) ∧
      CommonOutputs e cs (outs ++ [(.flag f,n)]) (vs.push v) r k := by
  refine ⟨_, rfl, common.of_eval valid regs flags (eval := fun args mem =>
    let s := Op.state pc (Reg.operands R F) args mem
    (EffectPart.flag f).value (e s) s) (ix := ix) ?_⟩
  intro t related
  simp only [state_operands ok related pc, EffectPart.value_fresh spec.reads spec.closed spec.params has fresh t]

end ProvableZdr.Gate.CryptoBridge.AesGcm
