import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.Call
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.ReadRows
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Move
import Crypto.MarkedBlock

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser
open Hkdf.Proofs.Common.SHA256 Hkdf.Spec.Program
attribute [local instance] bodyBindings

def setupRows := end_pointer_correctRows ++ load_words_correctRows ++ state_pointer_correctRows

theorem setupChecked : _root_.Crypto.BlockRow.Checked
    (_root_.Crypto.BlockRow.restrict setupRows HkdfBody.table.guardedRamWrites?) setupRows := by
  apply _root_.Crypto.BlockRow.Checked.restrict
  intro row mem
  simp only [setupRows,List.mem_append] at mem
  rcases mem with (h | h) | h
  · exact (by check_block_rows end_pointer_correctRows : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites? end_pointer_correctRows) _ h
  · exact (by check_block_rows load_words_correctRows : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites? load_words_correctRows) _ h
  · exact (by check_block_rows state_pointer_correctRows : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites? state_pointer_correctRows) _ h

inductive SetupClass {text} (table : BodyTable text) (pc : BitVec 64) : Prop where
  | registers (row : RegisterRow table pc)
  | store (x : ScalarStore) (value : StoreSource x.bits) (row : x.Registered table) (ip : pc = x.pc) (op : x.op = .move value)
  | load (x : ScalarLoad) (off : Nat) (hi : off+x.bits/8 ≤ 32) (ip : pc = x.pc)
      (addr : ∀ r : RamState, x.addr r = r.regValue .rdi + BitVec.ofNat 64 off) (row : ReadRow table x .mov)

private def hashReads : List (ScalarLoad × Nat) :=
  [(⟨0x200095ec,2,.base 7 .none,32,3⟩,0), (⟨0x200095ee,4,.base 7 (.d8 4),32,14⟩,4),
   (⟨0x200095f2,3,.base 7 (.d8 8),32,0⟩,8), (⟨0x200095f5,4,.base 7 (.d8 12),32,9⟩,12),
   (⟨0x200095f9,4,.base 7 (.d8 16),32,8⟩,16), (⟨0x200095fd,4,.base 7 (.d8 20),32,10⟩,20),
   (⟨0x20009601,3,.base 7 (.d8 24),32,2⟩,24), (⟨0x2000960c,3,.base 7 (.d8 28),32,1⟩,28)]

private def regs : List (BitVec 64) := [0x200095da,0x200095dd,0x200095e1,0x2000960f]

private theorem readSite (x : ScalarLoad × Nat) (mem : x ∈ hashReads) : SetupClass HkdfBody.table x.1.pc := by
  simp only [hashReads,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact .load _ _ (by decide) rfl (fun _ => rfl) (by check_sha_read)

theorem setupClass {pc} (mem : pc ∈ setupRows.map _root_.Crypto.BlockRow.pc) : SetupClass HkdfBody.table pc := by
  have check : (setupRows.map _root_.Crypto.BlockRow.pc).all (fun p => decide
      (p ∈ regs ∨ moveAt p = true ∨ p ∈ hashReads.map (fun x => x.1.pc))) = true := by decide +kernel
  rcases of_decide_eq_true (List.all_eq_true.mp check pc mem) with reg | store | load
  · simp only [regs,List.mem_cons,List.not_mem_nil,or_false] at reg
    rcases reg with rfl | rfl | rfl | rfl
    all_goals exact .registers (by check_sha_register)
  · obtain ⟨x,v,row,ip,op⟩ := registeredMove store
    exact .store x v row ip op
  · obtain ⟨x,present,rfl⟩ := List.mem_map.mp load
    exact readSite x present

/-- All fourteen pre-loop instructions leave the hash-state pointer in RDI.
The check includes both pointer stores and all eight hash-word destinations. -/
theorem setupKeepsRDI {pc} (mem : pc ∈ setupRows.map _root_.Crypto.BlockRow.pc) :
    ∃ row, HkdfBody.table.lookup pc.toNat = some row ∧ ∀ k, .reg 7 ∉ (row.effect k).components := by
  have pcs : setupRows.map _root_.Crypto.BlockRow.pc = [0x200095da,0x200095dd,0x200095e1,0x200095e4,
    0x200095ec,0x200095ee,0x200095f2,0x200095f5,0x200095f9,0x200095fd,0x20009601,0x20009604,0x2000960c,0x2000960f] := rfl
  simp only [pcs,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
