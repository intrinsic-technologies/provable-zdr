import ProvableZdr.Gate.CryptoBridge.BodyRule
import ProvableZdr.Gate.CryptoBridge.Footprint
import ProvableZdr.Gate.CryptoBridge.Mapping
import ProvableZdr.Gate.CryptoBridge.Projected

namespace ProvableZdr.Gate.CryptoBridge
open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
attribute [local instance] bodyBindings

namespace BodyTable

/-- Total write function suitable for CertifiedInvocation.writes. -/
noncomputable def evaluatedWrites {text} (table : BodyTable text) (k : KernelState) (i : StepInputs) :=
  (table.writes? k i).getD []

/-- Recover one row from the lifted effect lookup and apply its process guard
to every oracle input at this cursor. -/
theorem ordinaryRowAt {text} (table : BodyTable text) {pc : Nat} {e : RamState → Effect} {k : KernelState}
    (effect : (table.lookup pc).map (·.ramEffect) = some e)
    (guard : ∀ row, table.lookup pc = some row → ∀ i : StepInputs, row.guard (attemptState k i.bits)) :
    ∃ row, table.lookup pc = some row ∧ row.ramEffect = e ∧ ∀ i : StepInputs, row.guard (attemptState k i.bits) := by
  cases found : table.lookup pc with
  | none => simp [found] at effect
  | some row => exact ⟨row, rfl, by simpa [found] using effect, guard row found⟩

structure OrdinaryRules {text} (row : LinkedRule text) : Prop where
  ram : StepEffect row.ramGuard (codeRange row.pc row.bytes) row.ramEffect
  ramExact : StepExact row.ramGuard (codeRange row.pc row.bytes) row.ramEffect
  process : ∀ t pf, StepEffectAt t pf row.guard (codeRange row.pc row.bytes) row.effect
  processExact : ∀ t pf, StepExactAt t pf row.guard (codeRange row.pc row.bytes) row.effect

/-- A single decoded ordinary instruction on the actual two machines. Both
memory equations and the footprint use the effects from this same table row. -/
structure OrdinarySuccessor {text} (table : BodyTable text) (row : LinkedRule text)
    (inside : Nat → Prop) (watch : BitVec 64 → Prop) (live : StatusFlag → Prop)
    (tid : Tid) (r t : RamState) (k u : KernelState) (i : StepInputs) : Prop where
  bare : X86.Machine.step r = some (.next t)
  ordinary : Ordinary tid k i u
  cpu : Ascon.AtCPU watch t u
  ramReady : ReadyToStep t
  kernelReady : ReadyToStepAt 0 false u
  flags : SameFlags live t u
  ramHeld : (row.ramEffect r).Holds r t
  kernelHeld : (row.effect (attemptState k i.bits)).Holds k u
  ramMemory : t.external = (applyWrites r (row.ramEffect r).writes).external
  decoded : (row.ramEffect r).writes = table.evaluatedWrites k i
  frame : FootprintFrame (table.evaluatedWrites k i) inside k u

theorem ordinaryStep {text} (table : BodyTable text) {row : LinkedRule text} (rules : OrdinaryRules row)
    {r : RamState} {k : KernelState} {watch tid live inside} (i : StepInputs)
    (found : table.lookup k.RIP.toNat = some row) (before : Ascon.AtCPU watch r k)
    (ref : KernelData.UserExecution k.external tid) (selected : k.external.userExecution? tid = some ref)
    (ready : ReadyToStep r) (kReady : ReadyToStepAt i.tsc i.pageFaultPresent k)
    (ramCode : CodeIn (codeRange row.pc row.bytes) r) (code : CodeIn (codeRange row.pc row.bytes) k)
    (ramPre : row.ramGuard r) (kernelPre : row.guard (attemptState k i.bits))
    (allowed : Machine.refusal (Attempt.fetch k.external) k.RIP = none)
    (agree : ProjectedEffects live r k (row.ramEffect r) (row.effect (attemptState k i.bits)))
    (full : ∀ wr ∈ (row.ramEffect r).writes, wr.Full)
    (bounded : ∀ wr ∈ (row.ramEffect r).writes, ∀ a, wr.component.Covers a → inside a.toNat)
    (separate : SeparateBacking (LinuxUserProofs.Memory.space k.external)) :
    ∃ t u, OrdinarySuccessor table row inside watch live tid r t k u i := by
  obtain ⟨t, u, bare, step, cpu, rr, rk, flags, held, heldK, memR, memK⟩ :=
    paired_step_projected rules.ram rules.ramExact ready ramCode ramPre ref selected before i kReady
      (rules.process _ _) (rules.processExact _ _) code kernelPre allowed agree full
      (fun _ _ a _ => separate.noWriteAlias watch a)
  have writes : table.evaluatedWrites k i = (row.effect (attemptState k i.bits)).writes := by
    simp only [evaluatedWrites, writes_of_lookup found, Option.getD_some]
  refine ⟨t, u, bare, step, cpu, rr, rk, flags, held, heldK, memR, agree.writes.trans writes.symm, ?_⟩
  rw [writes]
  apply FootprintFrame.of_effect heldK memK
  · intro c member a covers
    rcases Effect.mem_components.mp member with ⟨wr, hit, rfl⟩ | ⟨_, rfl⟩ | rfl
    · exact bounded wr (agree.writes ▸ hit) a covers
    · exact covers.elim
    · exact covers.elim
  · exact fun a _ _ _ b _ => separate.noWriteAlias (· = a) b

end BodyTable
end ProvableZdr.Gate.CryptoBridge
