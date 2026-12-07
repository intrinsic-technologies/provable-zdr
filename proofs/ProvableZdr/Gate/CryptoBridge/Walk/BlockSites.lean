import Crypto.MarkedBlock
import ProvableZdr.Gate.CryptoBridge.Walk.GuardedTrace

namespace ProvableZdr.Gate.Proof.Crypto
open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open CryptoBridge
attribute [local instance] bodyBindings

/-- A raw checked block identifies the actual reached PC even when the cursor has
parked between its instructions. The same tick also supplies the guard and byte bound. -/
theorem KeyReach.atBlockSite {text} {table : BodyTable text} {inside b watch initial small origin r p k}
    {before j length start allowed rows}
    (reach : KeyReach table inside b watch initial small origin (before+j) r p k)
    (entry : Advances b before initial start)
    (trace : _root_.Crypto.StoreTrace (_root_.Crypto.BlockRow.restrict rows table.guardedRamWrites?) b start length allowed)
    (index : j < length) :
    r.RIP ∈ rows.map _root_.Crypto.BlockRow.pc ∧ ∃ row, table.lookup r.RIP.toNat = some row ∧
    ReadyToStep r ∧ row.ramGuard r ∧ ∀ w ∈ (row.ramEffect r).writes, ∀ addr, w.component.Covers addr → allowed addr := by
  obtain ⟨ws, decoded, bound⟩ := reach.blockObservation entry (trace j index)
  obtain ⟨site, written⟩ := _root_.Crypto.BlockRow.restrict_hit decoded
  obtain ⟨row, found, ready, guard, rfl⟩ := BodyTable.guardedAt written
  exact ⟨site, row, found, ready, guard, fun w member a hit => bound a ⟨w, member, hit⟩⟩

end ProvableZdr.Gate.Proof.Crypto
