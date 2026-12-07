import ProvableZdr.Gate.Proof.Crypto.KeyImage

namespace ProvableZdr.Gate.Proof.Crypto
open CryptoBridge Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
attribute [local instance] bodyBindings

/-- Read an unchanged general-purpose register from the decoded process effect
and both CPU observations. This also applies to a mid-REP effect. -/
theorem KeyOwned.keepsRegister {text} {table : BodyTable text} {b inside watch r p k i t q u}
    (step : KeyOwned table b watch inside r p k i t q u) (before : Ascon.AtCPU watch r k)
    {row} (found : table.lookup k.RIP.toNat = some row) (reg : BitVec 5)
    (kept : .reg reg ∉ (row.effect (attemptState k i.bits)).components) :
    t.GPR[gprIndex reg] = r.GPR[gprIndex reg] := by
  obtain ⟨measured, lookup, _, _, physical⟩ := step.decoded
  cases Option.some.inj (lookup.symm.trans found)
  have same : u.GPR[gprIndex reg] = k.GPR[gprIndex reg] := by
    rcases physical with held | held <;> exact held.agrees.agree (.reg reg) kept rfl
  rw [step.fullCPU.regs, before.regs]
  exact same

/-- Pair a reached ordinary row on full RAM, restricted RAM and PID 1. The
selected CALL supplies code and backing on all three. Both effects remain
available to propagate block-local register and flag invariants. -/
theorem KeyReach.ordinaryRow {h e ret state initial f g n m j r p k}
    {w : Wrapper} (key : (operation w).2.image ≠ .aesGcm) {args : (operation w).1}
    (v : EntryView e.after initial) (reached : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall (operation w).2.image e ret)
    (machine : MachineReady initial) (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (here : KeyReach (keyBodyTable w key)
      (w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
      (returnBoundary initial) v.watch initial (runnerRAM v) e.after j r p k)
    {row : LinkedRule w.text} (found : (keyBodyTable w key).lookup k.RIP.toNat = some row)
    (rules : BodyTable.OrdinaryRules row) (free : refusalFree row.bytes = true)
    (length : 0 < row.bytes.length ∧ row.bytes.length ≤ 15)
    (rr : ReadyToStep r) (pr : ReadyToStep p) (kr : ReadyToStepAt 0 false k) (i : StepInputs)
    (bigPre : row.ramGuard r) (littlePre : row.ramGuard p) (kernelPre : row.guard (attemptState k i.bits))
    {live : StatusFlag → Prop}
    (big : ProjectedEffects live r k (row.ramEffect r) (row.effect (attemptState k i.bits)))
    (little : ProjectedEffects live p k (row.ramEffect p) (row.effect (attemptState k i.bits)))
    (full : ∀ wr ∈ (row.ramEffect r).writes, wr.Full)
    (bound : ∀ wr ∈ (row.ramEffect r).writes, ∀ a, wr.component.Covers a →
      w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat a.toNat) :
    let table := keyBodyTable w key
    let inside := w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat
    ∃ t q u, KeyOwned table (returnBoundary initial) v.watch inside r p k i t q u ∧
      BodyTable.OrdinarySuccessor table row inside v.watch live pid1 r t k u i ∧
      BodyTable.OrdinarySuccessor table row inside v.watch live pid1 p q k u i := by
  obtain ⟨_, _, _, _, cur⟩ := here.cursor src
  obtain ⟨large, small, text, sep⟩ := here.images key v reached ep call fp src
    (keyLoadedAtEntry valid) (keyLoadedAtEntry (keyRunnerValid w key fp machine valid))
  obtain ⟨_, bytes, codeR, codeK⟩ := keyRowFetch key large text cur.fullCPU.rip found
  obtain ⟨_, _, codeP, _⟩ := keyRowFetch key small text cur.smallCPU.rip found
  obtain ⟨ref, select⟩ := here.selected src (by obtain ⟨x, h, _⟩ := (deploymentAtCall reached ep call).user; exact ⟨x, h⟩)
  have pc : row.pc = k.RIP := BitVec.eq_of_toNat_eq (BodyTable.at_pc found).1
  have code : CodeIn (codeRange k.RIP row.bytes) k := pc ▸ codeK
  have accept := refusal_of_codeAt k row.bytes free (fun j hj => (code _ (mem_codeRange _ _ j hj)).2)
    (code.below length.1 (by omega))
  obtain ⟨t, u, first⟩ := (keyBodyTable w key).ordinaryStep rules i found cur.fullCPU ref select rr kr.of_inputs
    codeR codeK bigPre kernelPre accept big full bound sep
  have writes := little.writes.trans big.writes.symm
  obtain ⟨q, u', second⟩ := (keyBodyTable w key).ordinaryStep rules i found cur.smallCPU ref select pr kr.of_inputs
    codeP codeK littlePre kernelPre accept little (writes ▸ full) (writes ▸ bound) sep
  cases (Step.Result.next.inj (first.ordinary.step.symm.trans second.ordinary.step)).1
  exact ⟨t, q, _, KeyOwned.ofOrdinary first second found bytes code kr, first, second⟩

end ProvableZdr.Gate.Proof.Crypto
