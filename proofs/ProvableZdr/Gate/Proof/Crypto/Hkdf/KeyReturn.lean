import Hkdf.Proofs.Key.Tail
import ProvableZdr.Gate.CryptoBridge.Body.Hkdf
import ProvableZdr.Gate.CryptoBridge.Walk.BlockSites
import ProvableZdr.Gate.CryptoBridge.Walk.BlockRegistration

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge Hkdf.Spec.Program
open Hkdf.Proofs.Common.Machine Hkdf.Proofs.Key
attribute [local instance] bodyBindings

def keyReturnRows := Tail.Copy.rows ++ Tail.Epilogue.rows

private theorem keyCopyRegistered : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites? Tail.Copy.rows := by
  check_block_rows Tail.Copy.rows

private theorem keyExitRegistered : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites? Tail.Epilogue.rows := by
  intro row member
  simp only [Tail.Epilogue.rows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro s pc rd raw
    apply BodyTable.checkRawRow _ rfl ?_ (fun _ => rfl) pc rd raw
    intro r ip guard
    first | exact ip | exact ⟨ip,guard.read.readable⟩ | exact ⟨⟨ip, guard.1.read.readable⟩,guard.2⟩

/-- The same key helper exit is used for long and short keys. All eight output
stores, including the RBX-based stores, are within the original 64 bytes. -/
theorem keyReturnTrace {initial s b key} (ctx : Context initial b key) (input : Ready initial b key s) :
    ∃ final, Advances b 24 s final ∧
      _root_.Crypto.StoreTrace (_root_.Crypto.BlockRow.restrict keyReturnRows HkdfBody.table.guardedRamWrites?) b s 24
        (fun a => (Component.mem (initial.regValue .rdi) 64).Covers a) ∧
      CalleeResult initial final b 64 stackBytes ∧
      (registerRegion initial .rdi 64).HasBytes final.external (Hkdf.Proofs.Common.HMAC.keyBlock key) :=
  Tail.finish_checked ctx input _
    (keyCopyRegistered.restrictTo (allRows := keyReturnRows) (fun _ h => List.mem_append_left _ h))
    (keyExitRegistered.restrictTo (allRows := keyReturnRows) (fun _ h => List.mem_append_right _ h))

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
