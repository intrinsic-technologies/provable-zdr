import ProvableZdr.Gate.CryptoBridge.AesGcm.MapFlags
import ProvableZdr.Gate.CryptoBridge.AesGcm.RepeatLoop
import ProvableZdr.Gate.CryptoBridge.AesGcm.Remap

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.CFG _root_.AesGcm.CFG.Lift

/-- The aggregate result occurs after the actual RCX count, with one
instruction executed for an initially empty repeat. -/
theorem RepeatOp.aggregate_result [inst : Bindings] (op : RepeatOp) (stride : Prelude.UnitStringStride inst)
    {p r} (guard : op.aggregatePre p r) (ready : ReadyToStep r) (code : CodeIn (codeRange p op.bytes) r) :
    let t := nextStates (max (rcx.read r).toNat 1) r
    ReadyToStep t ∧ (op.aggregate p r).Holds r t := by
  have rex : RexWPrefix (0x48 : UInt8).toBitVec := by decide
  rcases guard with ⟨ip, zero⟩ | positive
  · have digits : (rcx.read r).toNat = 0 := by change rcx.read r = 0 at zero; rw [zero]; rfl
    have rule : StepEffect (fun s : RamState => s.RIP = p ∧ rcx.read s = 0) (codeRange p op.bytes)
        (op.aggregate p) := by
      cases op with
      | stosb => exact rep_stosb_zero
      | stosq => exact rep_stosq_zero rex
      | movsb => exact rep_movsb_zero
      | movsq => exact rep_movsq_zero rex
    obtain ⟨t, concrete, rdy, held⟩ := rule r ready code ⟨ip,zero⟩
    simpa only [digits, Nat.max_eq_right (Nat.zero_le 1), nextStates_one, nextState_of_step concrete]
      using And.intro rdy held
  · cases op with
    | stosb =>
      obtain ⟨rdy, _, held⟩ := rep_stosb_steps stride p r ready code positive
      exact ⟨rdy, held⟩
    | stosq =>
      obtain ⟨rdy, _, held⟩ := rep_stosq_steps stride p 0x48 rex r ready code positive
      exact ⟨rdy, held⟩
    | movsb =>
      obtain ⟨rdy, _, held⟩ := rep_movsb_steps stride p r ready code positive
      exact ⟨rdy, held⟩
    | movsq =>
      obtain ⟨rdy, _, held⟩ := rep_movsq_steps stride p 0x48 rex r ready code positive
      exact ⟨rdy, held⟩

/-- Retain the exact step index even when Linux interposes other decisions;
only an actual RAM step advances the index. -/
theorem repeat_index_succ [Bindings] {j : Nat} {entry r t : RamState} (atIndex : r = nextStates j entry)
    (step : Machine.step r = some (.next t)) : t = nextStates (j+1) entry := by
  rw [Nat.add_comm j 1, nextStates_add, nextStates_one, ← atIndex, nextState_of_step step]

/-- REP updates no status flags. The lifted remap determines the exact flag
agreement to carry from the first through the last physical iteration. -/
theorem RepeatOp.live_flags [Bindings] (op : RepeatOp) {p ib R F cs}
    (spec : InstrSpec p ib (op.aggregatePre p) (op.aggregate p) R F cs) {ρ ρ' outs n}
    (remap : RemapOk ρ outs cs ρ') {vs : Values Value n} {r : RamState} {k : LinuxUser.KernelState} {small}
    (incoming : SameFlags (mappedFlag ρ) r k)
    (common : CommonOutputs (op.aggregate p) cs outs vs {r with external := small} k) :
    SameFlags (mappedFlag ρ') r k := by
  intro f used
  obtain ⟨b, a, z⟩ := map_outputs (r := {r with external := small}) spec remap incoming common f used
  have eq := a.trans z.symm
  have preserved (t : RamState) : (op.aggregate p t).flags = none := by cases op <;> rfl
  simpa only [Effect.flag, preserved, withProcessFlags_status, Option.some.injEq] using eq

/-- Rejoin the lifted instruction's register map and restricted store on
the actual last iteration of the selected RAM, using its aggregate effect. -/
theorem RepeatOp.remap_at_end [inst : Bindings] (op : RepeatOp) (stride : Prelude.UnitStringStride inst)
    {p ib R F cs} (spec : InstrSpec p ib (op.aggregatePre p) (op.aggregate p) R F cs)
    {ρ ρ' outs} (remap : RemapOk ρ outs cs ρ') {n} {vs : Values Value n}
    {ix : Vector (Fin n) (Reg.operands R F).length} (args : operandsOk ρ (Reg.operands R F) ix = true)
    {r : RamState} {small : Ram} (ip : r.RIP = p) (regs : At ρ vs r) (ext : ExtendsStore small r.external)
    (valid : op.aggregatePre p {r with external := small}) (ready : ReadyToStep r)
    (bytes : CodeIn (codeRange p op.bytes) r)
    (outsOK : ∀ oj ∈ outs, EffectPart.Valid (op.aggregate p) cs oj.1 ∧
      ∃ h : oj.2 < n, vs[oj.2] = oj.1.value (op.aggregate p r) r)
    {code v nextMem} (eval : (Op.exec p (op.aggregatePre p) (op.aggregate p) (Reg.operands R F)).eval
      code (vs.select ix) small = some (v,nextMem)) :
    let t := nextStates (max (rcx.read r).toNat 1) r
    ReadyToStep t ∧ (op.aggregate p r).Holds r t ∧ At ρ' (vs.push v) t ∧ ExtendsStore nextMem t.external := by
  have raw := op.full_pre valid ext
  have same := op.full_effect valid ext
  obtain ⟨rt, held⟩ := op.aggregate_result stride raw ready bytes
  obtain ⟨_, _, _, partialPresent, _⟩ := lifted_instruction spec args (r := {r with external := small})
    ip (at_external regs small) eval
  have present : WritesPresent (op.aggregate p r) r.external := by
    rw [same] at partialPresent
    intro c member a hit
    obtain ⟨b, found⟩ := Option.isSome_iff_exists.mp (partialPresent c member a hit)
    exact Option.isSome_iff_exists.mpr ⟨b, ext a b found⟩
  exact ⟨rt, held, cursor_successor spec remap args ip regs ext same outsOK eval held
    (external_eq_of_holds held (spec.isLocal.full r) present)⟩

end ProvableZdr.Gate.CryptoBridge.AesGcm
