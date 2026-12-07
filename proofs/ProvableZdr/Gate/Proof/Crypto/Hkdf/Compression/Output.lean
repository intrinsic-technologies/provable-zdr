import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.LoopTrace
import ProvableZdr.Gate.CryptoBridge.Walk.BlockRegistration
import ProvableZdr.Gate.CryptoBridge.Walk.HkdfScalarStores
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarStoreReached
import Hkdf.Proofs.Common.SHA256.Return.Stores

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge Hkdf.Spec Hkdf.Spec.Program
open Hkdf.Proofs.Common.Machine Hkdf.Proofs.Common.SHA256
attribute [local instance] bodyBindings

private theorem located : ∀ j : Fin 8, (HkdfBody.scalarStoreAt? (outputStorePC j)).isSome := by decide +kernel

private def outputStore (j : Fin 8) : ScalarStore := (HkdfBody.scalarStoreAt? (outputStorePC j)).get (located j)

private theorem outputStore_shape (j : Fin 8) (s : RamState) :
    (outputStore j).bits = 32 ∧ ScalarStore.rmw (outputStore j).op = false ∧
    (outputStore j).addr s = s.regValue .rdi + BitVec.ofNat 64 (4 * ((j.val + 1) % 8)) := by
  rcases j with ⟨j, hj⟩
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals refine ⟨rfl, rfl, ?_⟩
  all_goals try rfl
  have mode : (outputStore ⟨7,hj⟩).mode = .base 7 .none := rfl
  simp only [ScalarStore.addr, mode, AddrMode.addr, Disp.value]
  change AddrMode.reg64 7 s + (0 : BitVec 64) = s.regValue .rdi + (0 : BitVec 64)
  rfl

private theorem outputRow {initial s} (j : Fin 8) (live : OutputStoreAt initial j s) :
    ∃ ws, HkdfBody.table.guardedRamWrites? s = some ws ∧
      ∀ a, _root_.Crypto.WritesByte ws a → (Component.mem (initial.regValue .rdi) 32).Covers a := by
  let x := outputStore j
  have sel : HkdfBody.scalarStoreAt? (outputStorePC j) = some x := (Option.some_get (located j)).symm
  obtain ⟨pos, registered⟩ := HkdfBody.scalarStoreAt_registered sel
  obtain ⟨row, found, checked, _⟩ := registered.row
  obtain ⟨pc, ptr, ready, writable⟩ := live
  obtain ⟨width, plain, addr⟩ := outputStore_shape j s
  have size : x.bits / 8 = 4 := by change (outputStore j).bits / 8 = 4; rw [width]
  have guard : row.ramGuard s := by
    rw [checked.bareGuard]
    simp only [ScalarStore.rawGuard, show ScalarStore.rmw x.op = false from plain, Bool.false_eq_true, ↓reduceIte]
    exact ⟨pc.trans pos.symm, by rw [show x.addr s = _ from addr, size]; exact ⟨writable.low, writable.mem, writable.tables⟩⟩
  have here : s.RIP = x.pc := pc.trans pos.symm
  refine ⟨(row.ramEffect s).writes, by simp [BodyTable.guardedRamWrites?, here, found, ready, guard], ?_⟩
  rintro a ⟨w, hw, hit⟩
  rw [checked.bareEffect] at hw
  change w ∈ [_] at hw
  cases List.mem_singleton.mp hw
  change (Component.mem (x.addr s) (x.bits / 8)).Covers a at hit
  rw [show x.addr s = _ from addr, ptr, size] at hit
  exact memWordWithin (off := 4*((j.val+1)%8)) (width := 4) (by omega) hit

/-- After restoring RDI, all eight stores use the SHA caller's original hash
pointer. Their measured scalar operands and guards hold at each exact tick. -/
theorem outputTrace {initial current : RamState} {b original hash input count}
    (pre : CompressionPre initial b original input count) (state : OutputState initial current hash [])
    (pc : current.RIP = 0x2000bdac) :
    ∃ t, Advances b 8 current t ∧ FrameState initial t ∧ t.RIP = 0x2000bdc7 ∧
      HashStateAt t (initial.regValue .rdi) hash ∧
      _root_.Crypto.StoreTrace HkdfBody.table.guardedRamWrites? b current 8
        ((Component.mem (initial.regValue .rdi) 32).Covers) := by
  obtain ⟨atStore, t, run, frame, ip, words⟩ := store_output_words_observed pre state pc
  exact ⟨t, run, frame, ip, words, fun j hj => (atStore ⟨j, hj⟩).map (fun _ => outputRow ⟨j, hj⟩)⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
