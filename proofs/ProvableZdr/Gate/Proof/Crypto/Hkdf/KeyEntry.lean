import Hkdf.Proofs.Key.Entry
import ProvableZdr.Gate.Proof.Crypto.Hkdf.KeyCalls
import ProvableZdr.Gate.CryptoBridge.Walk.BlockRegistration
import ProvableZdr.Gate.CryptoBridge.Walk.BlockSites

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge Hkdf.Spec.Program Spec.Gate
open Hkdf.Proofs Hkdf.Proofs.Common.Machine Hkdf.Proofs.Key.Entry
attribute [local instance] bodyBindings

private def keyFrameRows := Save.rows ++ Zero.rows

private theorem keySaveRowsChecked : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites? Save.rows := by
  check_block_rows Save.rows

private theorem keyZeroRowsChecked : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites? Zero.rows := by
  check_block_rows Zero.rows

/-- The first seventeen instructions of the key helper include five saves, the
allocation, clearing the 64-byte block, and the actual short/long key test. -/
theorem keyEntryTrace {s b key} (ctx : Key.Context s b key) :
    ∃ t, Advances b 17 s t ∧ Key.Prepared s b t ∧
      ((key.size ≤ 64 ∧ t.RIP = 0x20016380) ∨ (64 < key.size ∧ t.RIP = 0x2001638e)) ∧
      _root_.Crypto.StoreTrace HkdfBody.table.guardedRamWrites? b s 17 (fun a => (Stack.region s Key.stackBytes).Contains a.toNat) := by
  obtain ⟨u,m,t,saved,trace,cmp,ready,prior,jump,readyM,last,post,branch⟩ := prepare_checked ctx _
    (keySaveRowsChecked.restrictTo (allRows := keyFrameRows) (fun _ mem => List.mem_append_left _ mem))
    (keyZeroRowsChecked.restrictTo (allRows := keyFrameRows) (fun _ mem => List.mem_append_right _ mem))
  have cmpTrace : _root_.Crypto.StoreTrace HkdfBody.table.guardedRamWrites? b u 1 (fun _ => False) := by
    have row : ∃ row, HkdfBody.table.lookup 0x2001637a = some row ∧
        row.ramGuard u ∧ (row.ramEffect u).writes = [] := ⟨_,rfl,cmp,rfl⟩
    obtain ⟨row,found,guard,empty⟩ := row
    apply _root_.Crypto.StoreTrace.one (ws := [])
    · simp [BodyTable.guardedRamWrites?, cmp, found, ready, guard, empty]
    · rintro _ ⟨_, member, _⟩; exact (List.not_mem_nil member).elim
  have jumpTrace : _root_.Crypto.StoreTrace HkdfBody.table.guardedRamWrites? b m 1 (fun _ => False) := by
    have row : ∃ row, HkdfBody.table.lookup 0x2001637e = some row ∧
        row.ramGuard m ∧ (row.ramEffect m).writes = [] :=
      ⟨_,rfl,⟨jump, fun _ => by crypto_decide_ram⟩,rfl⟩
    obtain ⟨row,found,guard,empty⟩ := row
    apply _root_.Crypto.StoreTrace.one (ws := [])
    · simp [BodyTable.guardedRamWrites?, jump, found, readyM, guard, empty]
    · rintro _ ⟨_, member, _⟩; exact (List.not_mem_nil member).elim
  exact ⟨t,(saved.trans prior).trans last,post,branch,
    trace.of_restrict.append saved ((cmpTrace.append prior jumpTrace).mono (fun _ h => h.elim))⟩

theorem stackInside {initial saved : RamState} {e ret} (v : EntryView e.after initial) (call : CryptoCall .hkdf e ret)
    {outer size depth : Nat} (stack : Stack.Valid initial outer) (fit : depth + size ≤ outer)
    (sp : stackPtr saved = stackPtr initial - BitVec.ofNat 64 depth) {a}
    (hit : (Stack.region saved size).Contains a) (below : 8 ≤ depth := by first | decide | omega) :
    (stackPtr e.after).toNat - outer ≤ a ∧ a < (stackPtr e.after).toNat := by
  have base := Hkdf.Proofs.Common.CallFrame.stack_sub_toNat stack (offset := depth) (by omega)
  have eq : stackPtr initial = stackPtr e.after := v.registers .rsp
  have room : outer ≤ (stackPtr initial).toNat := stack.2.2.1
  obtain ⟨lo,hi⟩ := hit
  change (stackPtr saved).toNat - size ≤ a at lo
  rw [stack_region_end,sp,base] at hi
  rw [sp,base] at lo
  rw [← eq]
  omega

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
