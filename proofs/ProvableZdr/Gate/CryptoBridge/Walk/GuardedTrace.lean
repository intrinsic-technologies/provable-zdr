import Crypto.BlockRows
import ProvableZdr.Gate.CryptoBridge.Walk.RawReach

namespace ProvableZdr.Gate.CryptoBridge.BodyTable
open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

/-- Select the measured raw row on a ready state satisfying its own
measured guard. A trace for this decoder therefore supplies both at every tick. -/
noncomputable def guardedRamWrites? {text} (table : BodyTable text) (r : RamState) : Option (List Write) := by
  classical
  exact (table.lookup r.RIP.toNat).bind fun row =>
    if ReadyToStep r ∧ row.ramGuard r then some (row.ramEffect r).writes else none

theorem guardedAt {text} {table : BodyTable text} {r : RamState} {ws}
    (hit : table.guardedRamWrites? r = some ws) :
    ∃ row, table.lookup r.RIP.toNat = some row ∧ ReadyToStep r ∧ row.ramGuard r ∧
      (row.ramEffect r).writes = ws := by
  classical
  unfold guardedRamWrites? at hit
  cases found : table.lookup r.RIP.toNat with
  | none => simp [found] at hit
  | some row =>
    simp only [found, Option.bind_some] at hit
    split at hit
    · rename_i ready
      exact ⟨row, rfl, ready.1, ready.2, Option.some.inj hit⟩
    · contradiction

/-- Match the raw proof's precise local precondition to the measured rule's
guard. Equality of destinations suffices for per-step store bounds. -/
theorem checkRawRow {text} {table : BodyTable text} (x : _root_.Crypto.BlockRow)
    {row} (found : table.lookup x.pc.toNat = some row)
    (guard : ∀ s, s.RIP = x.pc → x.guard s → row.ramGuard s)
    (components : ∀ s, (row.ramEffect s).writes.map Write.component = (x.effect s).writes.map Write.component)
    {s} (pc : s.RIP = x.pc) (ready : ReadyToStep s) (pre : x.guard s) :
    _root_.Crypto.DecodedWithin table.guardedRamWrites? s (x.effect s) := by
  apply _root_.Crypto.DecodedWithin.of_components (ws := (row.ramEffect s).writes) _ (components s)
  simp [guardedRamWrites?, pc, found, ready, guard s pc pre]

end ProvableZdr.Gate.CryptoBridge.BodyTable

namespace ProvableZdr.Gate.Proof.Crypto
open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open CryptoBridge
attribute [local instance] bodyBindings

/-- At the reached tick recover the actual table row, its bare readiness and
guard, and its evaluated byte bound from the same guarded block trace. -/
theorem KeyReach.guardedAtTick {text} {table : BodyTable text} {inside b watch initial small origin r p k}
    {before j length start allowed}
    (reach : KeyReach table inside b watch initial small origin (before+j) r p k)
    (entry : Advances b before initial start)
    (trace : _root_.Crypto.StoreTrace table.guardedRamWrites? b start length allowed) (index : j < length) :
    ∃ row, table.lookup r.RIP.toNat = some row ∧ ReadyToStep r ∧ row.ramGuard r ∧
      ∀ w ∈ (row.ramEffect r).writes, ∀ addr, w.component.Covers addr → allowed addr := by
  obtain ⟨ws, decoded, bound⟩ := reach.blockObservation entry (trace j index)
  obtain ⟨row, found, ready, guard, rfl⟩ := BodyTable.guardedAt decoded
  exact ⟨row, found, ready, guard, fun w member a hit => bound a ⟨w,member,hit⟩⟩

end ProvableZdr.Gate.Proof.Crypto
