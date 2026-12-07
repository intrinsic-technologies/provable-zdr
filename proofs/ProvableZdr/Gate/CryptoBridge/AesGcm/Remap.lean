import ProvableZdr.Gate.CryptoBridge.AesGcm.LiftedInstruction
import ProvableZdr.Gate.CryptoBridge.AesGcm.PartialMemory

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.CFG _root_.AesGcm.CFG.Lift

/-- Changing the external RAM leaves every SSA register observation intact. -/
theorem reg_read_external (reg : Reg) (t : RamState) (mem : Ram) :
    reg.read {t with external := mem} = reg.read t := by cases reg <;> rfl

theorem at_external {ρ n} {regs : Values Value n} {t : RamState} (h : At ρ regs t) (mem : Ram) :
    At ρ regs {t with external := mem} := by
  intro i j hit
  obtain ⟨lt, val⟩ := h i j hit
  exact ⟨lt, val.trans (reg_read_external _ _ _).symm⟩

/-- Apply the primitive generator's remap to the actual successor returned by
a paired instruction. This is the register-update part of Lift.exec_run. -/
theorem remap_of_effect [Bindings] {ρ ρ' : RegMap} {pc ib pre e R F cs}
    (spec : InstrSpec pc ib pre e R F cs) {outs} (remap : RemapOk ρ outs cs ρ')
    {n} {regs : Values Value n} {t t' : RamState} (hat : At ρ regs t)
    (houts : ∀ oj ∈ outs, EffectPart.Valid e cs oj.1 ∧ ∃ h : oj.2 < n, regs[oj.2] = oj.1.value (e t) t)
    (hholds : (e t).Holds t t') (v : Value) : At ρ' (regs.push v) t' := by
  have hfull := spec.isLocal.full t
  intro i j hj
  rcases remap i j hj with hout | ⟨hnc, hρ⟩
  · obtain ⟨hvalid, hjn, hval⟩ := houts _ hout
    refine ⟨Nat.lt_succ_of_lt hjn, ?_⟩
    rw [Vector.getElem_push_lt hjn, hval]
    cases hr : Reg.ofIndex i with
    | flag f =>
      simp only [hr, EffectPart.ofReg, EffectPart.Valid] at hvalid ⊢
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hvalid t)
      have hflag := hholds.flag f
      rw [hb] at hflag
      simp only [EffectPart.value, hb, Option.getD_some, Reg.read]
      rw [show (StatusFlags.ofRFLAGS t'.RFLAGS).get f = b from hflag]
    | _ =>
      simp only [hr, EffectPart.ofReg] at hvalid ⊢
      obtain ⟨hnf, hncc, hcs⟩ := hvalid
      simp only [EffectPart.value]
      refine (writtenValue_of_holds hnf hncc (Write.allHold_iff.mp hholds.writes) hfull ?_).symm
      have hmem := (spec.components t _ (Reg.component_isMem _)).mpr hcs
      rcases Effect.mem_components.mp hmem with h | ⟨-, h⟩ | h
      · exact h
      · exact absurd h (Reg.component_ne_flags hnf)
      · exact absurd h (Reg.component_ne_rip _)
  · obtain ⟨hjn, hval⟩ := hat i j hρ
    refine ⟨Nat.lt_succ_of_lt hjn, ?_⟩
    rw [Vector.getElem_push_lt hjn, hval]
    refine (Reg.read_of_agreesExcept hholds.agrees fun hc => hnc ?_).symm
    exact (spec.components t _ (Reg.component_isMem _)).mp hc

/-- The interpreted store and register map follow the real successor of the
chosen RAM instruction even when that RAM contains additional allocated cells. -/
theorem cursor_successor [Bindings] {ρ ρ' : RegMap} {pc ib pre e R F cs}
    (spec : InstrSpec pc ib pre e R F cs) {outs} (remap : RemapOk ρ outs cs ρ')
    {n} {regs : Values Value n} {t u : RamState} {small : Ram} {code}
    {args : Vector (Fin n) (Reg.operands R F).length} (argsOK : operandsOk ρ (Reg.operands R F) args = true)
    (ip : t.RIP = pc) (regsOK : At ρ regs t) (extendsStore : ExtendsStore small t.external)
    (evaluated : e {t with external := small} = e t)
    (outsOK : ∀ oj ∈ outs, EffectPart.Valid e cs oj.1 ∧ ∃ h : oj.2 < n, regs[oj.2] = oj.1.value (e t) t)
    {v mem'} (exec : (Op.exec pc pre e (Reg.operands R F)).eval code (regs.select args) small = some (v,mem'))
    (held : (e t).Holds t u) (exactStore : u.external = (applyWrites t (e t).writes).external) :
    At ρ' (regs.push v) u ∧ ExtendsStore mem' u.external := by
  refine ⟨remap_of_effect spec remap regsOK outsOK held v, ?_⟩
  have step := lifted_instruction spec argsOK (r := {t with external := small}) ip (at_external regsOK small) exec
  rw [step.2.2.2.2, evaluated, exactStore]
  exact ExtendsStore.apply_writes (s := {t with external := small}) (t := t) extendsStore _

end ProvableZdr.Gate.CryptoBridge.AesGcm
