import ProvableZdr.Gate.CryptoBridge.Walk.ScalarStoreAccess

namespace ProvableZdr.Gate.CryptoBridge.ScalarStore
open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Proof Spec Spec.Gate
attribute [local instance] bodyBindings

/-- Lookup of a measured ordinary store with all four backend rules. -/
structure Registered {text} (table : BodyTable text) (x : ScalarStore) : Prop where
  wholeBytes : x.bits % 8 = 0
  row : ∃ row, table.lookup x.pc.toNat = some row ∧ x.Checked row ∧ BodyTable.OrdinaryRules row ∧
    refusalFree row.bytes = true ∧ 0 < row.bytes.length ∧ row.bytes.length ≤ 15

def ordinaryTag {text} (row : LinkedRule text) : Bool :=
  match row.evidence with | .ordinary .. => true | .repeated .. => false

theorem register {text} {table : BodyTable text} {x : ScalarStore} {row}
    (found : table.lookup x.pc.toNat = some row) (checked : x.Checked row) (aligned : x.bits % 8 = 0)
    (encoding : ordinaryTag row && refusalFree row.bytes && decide (0 < row.bytes.length ∧ row.bytes.length ≤ 15) = true) :
    Registered table x := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at encoding
  obtain ⟨⟨tag, free⟩, len⟩ := encoding
  refine ⟨aligned, row, found, checked, ?_, free, len⟩
  unfold ordinaryTag at tag
  cases kind : row.evidence with
  | ordinary ks ke rs re => exact ⟨rs, re, ks, ke⟩
  | repeated _ _ _ _ _ _ => simp [kind] at tag

/-- A guarded bounded scalar store has a first-try PID 1 successor and both raw
successors, with the same evaluated writes and ready states for the next row. -/
theorem owned {text} {table : BodyTable text} {x : ScalarStore} (registered : Registered table x)
    {b origin initial im j inside r p k live} {v : Crypto.EntryView origin initial} (fp : Crypto.Footprint v im)
    (here : Crypto.KeyReach table inside b v.watch initial (Crypto.runnerRAM v) origin j r p k)
    (position : k.RIP = x.pc) {row} (found : table.lookup k.RIP.toNat = some row)
    (fullCPU : Ascon.AtCPU v.watch r k) (smallCPU : Ascon.AtCPU v.watch p k)
    (fullFlags : SameFlags (Incoming x.op live) r k) (smallFlags : SameFlags (Incoming x.op live) p k)
    (bigInputs : x.FlagInputEq r k) (smallInputs : x.FlagInputEq p k)
    (defined : ∀ f, live f → Live x.op f)
    (ref : KernelData.UserExecution k.external pid1) (selected : k.external.userExecution? pid1 = some ref)
    (rr : ReadyToStep r) (pr : ReadyToStep p) (kr : ReadyToStepAt 0 false k)
    (codeR : CodeIn (codeRange row.pc row.bytes) r) (codeP : CodeIn (codeRange row.pc row.bytes) p)
    (codeK : CodeIn (codeRange row.pc row.bytes) k) (bytes : HoldsBytes r.external r.RIP.toNat row.bytes)
    (resident : AesGcm.ResidentFootprint (LinuxUserProofs.Memory.space k.external) inside)
    (watched : rmw x.op = true → ∀ a : BitVec 64, a.toNat < 2^32 → inside a.toNat → v.watch a)
    (separate : SeparateBacking (LinuxUserProofs.Memory.space k.external))
    (guard : row.ramGuard r) (bounded : ∀ wr ∈ (row.ramEffect r).writes, ∀ addr, wr.component.Covers addr → inside addr.toNat)
    (i : StepInputs) : ∃ t q u, Crypto.KeyOwned table b v.watch inside r p k i t q u ∧
      ReadyToStep t ∧ ReadyToStep q ∧ ReadyToStepAt 0 false u ∧ SameFlags live t u ∧ SameFlags live q u := by
  obtain ⟨claimed, matched, checked, ordinary, free, positive, length⟩ := registered.row
  have lookup : table.lookup x.pc.toNat = some row := position ▸ found
  cases Option.some.inj (matched.symm.trans lookup)
  have pc : row.pc = k.RIP := BitVec.eq_of_toNat_eq (BodyTable.at_pc found).1
  have code : CodeIn (codeRange k.RIP row.bytes) k := pc ▸ codeK
  have allowed := refusal_of_codeAt k row.bytes free
    (fun j hj => (code _ (mem_codeRange _ _ j hj)).2) (code.below positive (by omega))
  obtain ⟨pGuard, kGuard, readFull, readSmall⟩ := access checked fp here fullCPU smallCPU resident watched guard bounded i
  have big := projected checked i (x.effect_eq fullCPU.regs bigInputs readFull) fullFlags defined
  have small := projected checked i (x.effect_eq smallCPU.regs smallInputs readSmall) smallFlags defined
  have full {a : RamState} : ∀ wr ∈ (row.ramEffect a).writes, wr.Full := checked.bareEffect ▸ x.full a registered.wholeBytes
  obtain ⟨t, u, left⟩ := table.ordinaryStep ordinary i found fullCPU ref selected rr kr.of_inputs codeR codeK
    guard kGuard allowed big full bounded separate
  have same : (row.ramEffect p).writes = (row.ramEffect r).writes := small.writes.trans big.writes.symm
  obtain ⟨q, u', right⟩ := table.ordinaryStep ordinary i found smallCPU ref selected pr kr.of_inputs codeP codeK
    pGuard kGuard allowed small full (same ▸ bounded) separate
  cases (Step.Result.next.inj (left.ordinary.step.symm.trans right.ordinary.step)).1
  exact ⟨t, q, _, Crypto.KeyOwned.ofOrdinary left right found bytes code kr, left.ramReady, right.ramReady,
    left.kernelReady, left.flags, right.flags⟩

end ProvableZdr.Gate.CryptoBridge.ScalarStore
